module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram9_run : box30328_16_gram5_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram5_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram5_right

private def box30328_16_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram5_right 0 0 5 7 (-163718317599947) false).map Grid.toRows)
private def box30328_16_gram9_left : Option (Grid 12) := box30328_16_gram9_leftRows.map Grid.ofRows
private theorem box30328_16_gram9_left_eq : splitChild? row30328Orientation.signs box30328_16_gram5_right 0 0 5 7 (-163718317599947) false = box30328_16_gram9_left := by decide +kernel

private def box30328_16_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram5_right 0 0 5 7 (-163718317599947) true).map Grid.toRows)
private def box30328_16_gram9_right : Option (Grid 12) := box30328_16_gram9_rightRows.map Grid.ofRows
private theorem box30328_16_gram9_right_eq : splitChild? row30328Orientation.signs box30328_16_gram5_right 0 0 5 7 (-163718317599947) true = box30328_16_gram9_right := by decide +kernel

private def box30328_16_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram9_left.bind (run row30328Orientation.signs 4 0xa1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_16_gram10_run0 : Option (Grid 12) := box30328_16_gram10_run0Rows.map Grid.ofRows
private theorem box30328_16_gram10_run0_eq : (box30328_16_gram9_left.bind (run row30328Orientation.signs 4 0xa1b5b2a572a5ba75)) = box30328_16_gram10_run0 := by decide +kernel

private theorem box30328_16_gram10_run : box30328_16_gram9_left.bind (run row30328Orientation.signs 4 0xa1b5b2a572a5ba75) = box30328_16_gram10_run0 :=
  box30328_16_gram10_run0_eq

private def box30328_16_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram10_run0 0 0 0 5 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram10_left : Option (Grid 12) := box30328_16_gram10_leftRows.map Grid.ofRows
private theorem box30328_16_gram10_left_eq : splitChild? row30328Orientation.signs box30328_16_gram10_run0 0 0 0 5 (91492429629098) false = box30328_16_gram10_left := by decide +kernel

private def box30328_16_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram10_run0 0 0 0 5 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram10_right : Option (Grid 12) := box30328_16_gram10_rightRows.map Grid.ofRows
private theorem box30328_16_gram10_right_eq : splitChild? row30328Orientation.signs box30328_16_gram10_run0 0 0 0 5 (91492429629098) true = box30328_16_gram10_right := by decide +kernel

private def box30328_16_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram10_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_16_gram11_run0 : Option (Grid 12) := box30328_16_gram11_run0Rows.map Grid.ofRows
private theorem box30328_16_gram11_run0_eq : (box30328_16_gram10_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_16_gram11_run0 := by decide +kernel

private theorem box30328_16_gram11_run : box30328_16_gram10_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_16_gram11_run0 :=
  box30328_16_gram11_run0_eq

private def box30328_16_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram11_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram11_left : Option (Grid 12) := box30328_16_gram11_leftRows.map Grid.ofRows
private theorem box30328_16_gram11_left_eq : splitChild? row30328Orientation.signs box30328_16_gram11_run0 0 0 0 7 (91492429629098) false = box30328_16_gram11_left := by decide +kernel

private def box30328_16_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram11_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram11_right : Option (Grid 12) := box30328_16_gram11_rightRows.map Grid.ofRows
private theorem box30328_16_gram11_right_eq : splitChild? row30328Orientation.signs box30328_16_gram11_run0 0 0 0 7 (91492429629098) true = box30328_16_gram11_right := by decide +kernel

private theorem box30328_16_gram12_run : box30328_16_gram11_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram11_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram11_left

private def box30328_16_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram11_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram12_left : Option (Grid 12) := box30328_16_gram12_leftRows.map Grid.ofRows
private theorem box30328_16_gram12_left_eq : splitChild? row30328Orientation.signs box30328_16_gram11_left 0 0 5 7 (-185323202973695) false = box30328_16_gram12_left := by decide +kernel

private def box30328_16_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram11_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram12_right : Option (Grid 12) := box30328_16_gram12_rightRows.map Grid.ofRows
private theorem box30328_16_gram12_right_eq : splitChild? row30328Orientation.signs box30328_16_gram11_left 0 0 5 7 (-185323202973695) true = box30328_16_gram12_right := by decide +kernel

private def box30328_16_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram12_left.bind (run row30328Orientation.signs 17 0xa075a072a05150a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram13_run0 : Option (Grid 12) := box30328_16_gram13_run0Rows.map Grid.ofRows
private theorem box30328_16_gram13_run0_eq : (box30328_16_gram12_left.bind (run row30328Orientation.signs 17 0xa075a072a05150a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75)) = box30328_16_gram13_run0 := by decide +kernel

private theorem box30328_16_gram13_run : box30328_16_gram12_left.bind (run row30328Orientation.signs 17 0xa075a072a05150a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75) = box30328_16_gram13_run0 :=
  box30328_16_gram13_run0_eq

def box30328_16_gram13 : Tree 12 := .close 17 0xa075a072a05150a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75
private theorem box30328_16_gram13_checked : box30328_16_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram13_run (by decide +kernel)

private def box30328_16_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram12_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_16_gram14_run0 : Option (Grid 12) := box30328_16_gram14_run0Rows.map Grid.ofRows
private theorem box30328_16_gram14_run0_eq : (box30328_16_gram12_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_16_gram14_run0 := by decide +kernel

private theorem box30328_16_gram14_run : box30328_16_gram12_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_16_gram14_run0 :=
  box30328_16_gram14_run0_eq

def box30328_16_gram14 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_16_gram14_checked : box30328_16_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram14_run (by decide +kernel)

def box30328_16_gram12 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram13 box30328_16_gram14
private theorem box30328_16_gram12_checked : box30328_16_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram12_run box30328_16_gram12_left_eq box30328_16_gram12_right_eq box30328_16_gram13_checked box30328_16_gram14_checked

private def box30328_16_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram11_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_16_gram15_run0 : Option (Grid 12) := box30328_16_gram15_run0Rows.map Grid.ofRows
private theorem box30328_16_gram15_run0_eq : (box30328_16_gram11_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_16_gram15_run0 := by decide +kernel

private theorem box30328_16_gram15_run : box30328_16_gram11_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_16_gram15_run0 :=
  box30328_16_gram15_run0_eq

private def box30328_16_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram15_run0 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram15_left : Option (Grid 12) := box30328_16_gram15_leftRows.map Grid.ofRows
private theorem box30328_16_gram15_left_eq : splitChild? row30328Orientation.signs box30328_16_gram15_run0 0 0 5 7 (-185323202973695) false = box30328_16_gram15_left := by decide +kernel

private def box30328_16_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram15_run0 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram15_right : Option (Grid 12) := box30328_16_gram15_rightRows.map Grid.ofRows
private theorem box30328_16_gram15_right_eq : splitChild? row30328Orientation.signs box30328_16_gram15_run0 0 0 5 7 (-185323202973695) true = box30328_16_gram15_right := by decide +kernel

private def box30328_16_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram15_left.bind (run row30328Orientation.signs 6 0x71a5a1b5b2a572a5ba753270))).map Grid.toRows)
private def box30328_16_gram16_run0 : Option (Grid 12) := box30328_16_gram16_run0Rows.map Grid.ofRows
private theorem box30328_16_gram16_run0_eq : (box30328_16_gram15_left.bind (run row30328Orientation.signs 6 0x71a5a1b5b2a572a5ba753270)) = box30328_16_gram16_run0 := by decide +kernel

private theorem box30328_16_gram16_run : box30328_16_gram15_left.bind (run row30328Orientation.signs 6 0x71a5a1b5b2a572a5ba753270) = box30328_16_gram16_run0 :=
  box30328_16_gram16_run0_eq

private def box30328_16_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram16_run0 0 0 0 5 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram16_left : Option (Grid 12) := box30328_16_gram16_leftRows.map Grid.ofRows
private theorem box30328_16_gram16_left_eq : splitChild? row30328Orientation.signs box30328_16_gram16_run0 0 0 0 5 (79948863757263) false = box30328_16_gram16_left := by decide +kernel

private def box30328_16_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram16_run0 0 0 0 5 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram16_right : Option (Grid 12) := box30328_16_gram16_rightRows.map Grid.ofRows
private theorem box30328_16_gram16_right_eq : splitChild? row30328Orientation.signs box30328_16_gram16_run0 0 0 0 5 (79948863757263) true = box30328_16_gram16_right := by decide +kernel

private def box30328_16_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_16_gram17_run0 : Option (Grid 12) := box30328_16_gram17_run0Rows.map Grid.ofRows
private theorem box30328_16_gram17_run0_eq : (box30328_16_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_16_gram17_run0 := by decide +kernel

private theorem box30328_16_gram17_run : box30328_16_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_16_gram17_run0 :=
  box30328_16_gram17_run0_eq

private def box30328_16_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram17_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram17_left : Option (Grid 12) := box30328_16_gram17_leftRows.map Grid.ofRows
private theorem box30328_16_gram17_left_eq : splitChild? row30328Orientation.signs box30328_16_gram17_run0 0 0 0 7 (103035995500932) false = box30328_16_gram17_left := by decide +kernel

private def box30328_16_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram17_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram17_right : Option (Grid 12) := box30328_16_gram17_rightRows.map Grid.ofRows
private theorem box30328_16_gram17_right_eq : splitChild? row30328Orientation.signs box30328_16_gram17_run0 0 0 0 7 (103035995500932) true = box30328_16_gram17_right := by decide +kernel

private def box30328_16_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram17_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210))).map Grid.toRows)
private def box30328_16_gram18_run0 : Option (Grid 12) := box30328_16_gram18_run0Rows.map Grid.ofRows
private theorem box30328_16_gram18_run0_eq : (box30328_16_gram17_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210)) = box30328_16_gram18_run0 := by decide +kernel

private theorem box30328_16_gram18_run : box30328_16_gram17_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210) = box30328_16_gram18_run0 :=
  box30328_16_gram18_run0_eq

def box30328_16_gram18 : Tree 12 := .close 4 0x70a5a075a0727210
private theorem box30328_16_gram18_checked : box30328_16_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram17_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram18_run (by decide +kernel)

private def box30328_16_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram17_right.bind (run row30328Orientation.signs 20 0x53705320321053b731b770b5b075b073b052b3a071203120b210b073b3a2a372a072327072307210))).map Grid.toRows)
private def box30328_16_gram19_run0 : Option (Grid 12) := box30328_16_gram19_run0Rows.map Grid.ofRows
private theorem box30328_16_gram19_run0_eq : (box30328_16_gram17_right.bind (run row30328Orientation.signs 20 0x53705320321053b731b770b5b075b073b052b3a071203120b210b073b3a2a372a072327072307210)) = box30328_16_gram19_run0 := by decide +kernel

private theorem box30328_16_gram19_run : box30328_16_gram17_right.bind (run row30328Orientation.signs 20 0x53705320321053b731b770b5b075b073b052b3a071203120b210b073b3a2a372a072327072307210) = box30328_16_gram19_run0 :=
  box30328_16_gram19_run0_eq

def box30328_16_gram19 : Tree 12 := .close 20 0x53705320321053b731b770b5b075b073b052b3a071203120b210b073b3a2a372a072327072307210
private theorem box30328_16_gram19_checked : box30328_16_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram17_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram19_run (by decide +kernel)

def box30328_16_gram17 : Tree 12 := .split 3 0xb052a0512150 0 7 (103035995500932) box30328_16_gram18 box30328_16_gram19
private theorem box30328_16_gram17_checked : box30328_16_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram17_run box30328_16_gram17_left_eq box30328_16_gram17_right_eq box30328_16_gram18_checked box30328_16_gram19_checked

private def box30328_16_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram16_right.bind (run row30328Orientation.signs 5 0x71203120b052a0512150))).map Grid.toRows)
private def box30328_16_gram20_run0 : Option (Grid 12) := box30328_16_gram20_run0Rows.map Grid.ofRows
private theorem box30328_16_gram20_run0_eq : (box30328_16_gram16_right.bind (run row30328Orientation.signs 5 0x71203120b052a0512150)) = box30328_16_gram20_run0 := by decide +kernel

private theorem box30328_16_gram20_run : box30328_16_gram16_right.bind (run row30328Orientation.signs 5 0x71203120b052a0512150) = box30328_16_gram20_run0 :=
  box30328_16_gram20_run0_eq

private def box30328_16_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram20_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram20_left : Option (Grid 12) := box30328_16_gram20_leftRows.map Grid.ofRows
private theorem box30328_16_gram20_left_eq : splitChild? row30328Orientation.signs box30328_16_gram20_run0 0 0 0 7 (103035995500932) false = box30328_16_gram20_left := by decide +kernel

private def box30328_16_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram20_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram20_right : Option (Grid 12) := box30328_16_gram20_rightRows.map Grid.ofRows
private theorem box30328_16_gram20_right_eq : splitChild? row30328Orientation.signs box30328_16_gram20_run0 0 0 0 7 (103035995500932) true = box30328_16_gram20_right := by decide +kernel

private def box30328_16_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram20_left.bind (run row30328Orientation.signs 19 0x705353705320321053b7b3703170b31031b771a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_16_gram21_run0 : Option (Grid 12) := box30328_16_gram21_run0Rows.map Grid.ofRows
private theorem box30328_16_gram21_run0_eq : (box30328_16_gram20_left.bind (run row30328Orientation.signs 19 0x705353705320321053b7b3703170b31031b771a5b073b3a2a372a172b052b271327071207210)) = box30328_16_gram21_run0 := by decide +kernel

private theorem box30328_16_gram21_run : box30328_16_gram20_left.bind (run row30328Orientation.signs 19 0x705353705320321053b7b3703170b31031b771a5b073b3a2a372a172b052b271327071207210) = box30328_16_gram21_run0 :=
  box30328_16_gram21_run0_eq

def box30328_16_gram21 : Tree 12 := .close 19 0x705353705320321053b7b3703170b31031b771a5b073b3a2a372a172b052b271327071207210
private theorem box30328_16_gram21_checked : box30328_16_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram21_run (by decide +kernel)

private def box30328_16_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram20_right.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_16_gram22_run0 : Option (Grid 12) := box30328_16_gram22_run0Rows.map Grid.ofRows
private theorem box30328_16_gram22_run0_eq : (box30328_16_gram20_right.bind (run row30328Orientation.signs 32 0x85636372763265325320321063b872b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b073b3a2a372a07232707230)) = box30328_16_gram22_run0 := by decide +kernel

private def box30328_16_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram22_run0.bind (run row30328Orientation.signs 5 0x85636372763265325320))).map Grid.toRows)
private def box30328_16_gram22_run32 : Option (Grid 12) := box30328_16_gram22_run32Rows.map Grid.ofRows
private theorem box30328_16_gram22_run32_eq : (box30328_16_gram22_run0.bind (run row30328Orientation.signs 5 0x85636372763265325320)) = box30328_16_gram22_run32 := by decide +kernel

private theorem box30328_16_gram22_run : box30328_16_gram20_right.bind (run row30328Orientation.signs 37 0x85636372763265325320321063b872b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b073b3a2a372a07232707230) = box30328_16_gram22_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x85636372763265325320321063b872b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b073b3a2a372a07232707230 box30328_16_gram22_run0_eq (box30328_16_gram22_run32_eq)

def box30328_16_gram22 : Tree 12 := .close 37 0x85636372763265325320321063b872b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0b250a12071203120b210b073b3a2a372a07232707230
private theorem box30328_16_gram22_checked : box30328_16_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram22_run (by decide +kernel)

def box30328_16_gram20 : Tree 12 := .split 5 0x71203120b052a0512150 0 7 (103035995500932) box30328_16_gram21 box30328_16_gram22
private theorem box30328_16_gram20_checked : box30328_16_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram20_run box30328_16_gram20_left_eq box30328_16_gram20_right_eq box30328_16_gram21_checked box30328_16_gram22_checked

def box30328_16_gram16 : Tree 12 := .split 6 0x71a5a1b5b2a572a5ba753270 0 5 (79948863757263) box30328_16_gram17 box30328_16_gram20
private theorem box30328_16_gram16_checked : box30328_16_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram16_run box30328_16_gram16_left_eq box30328_16_gram16_right_eq box30328_16_gram17_checked box30328_16_gram20_checked

private def box30328_16_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram15_right.bind (run row30328Orientation.signs 10 0xb3a2a37232707120721071a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram23_run0 : Option (Grid 12) := box30328_16_gram23_run0Rows.map Grid.ofRows
private theorem box30328_16_gram23_run0_eq : (box30328_16_gram15_right.bind (run row30328Orientation.signs 10 0xb3a2a37232707120721071a572b5a1b5b2a5ba75)) = box30328_16_gram23_run0 := by decide +kernel

private theorem box30328_16_gram23_run : box30328_16_gram15_right.bind (run row30328Orientation.signs 10 0xb3a2a37232707120721071a572b5a1b5b2a5ba75) = box30328_16_gram23_run0 :=
  box30328_16_gram23_run0_eq

private def box30328_16_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram23_run0 0 0 0 5 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram23_left : Option (Grid 12) := box30328_16_gram23_leftRows.map Grid.ofRows
private theorem box30328_16_gram23_left_eq : splitChild? row30328Orientation.signs box30328_16_gram23_run0 0 0 0 5 (79948863757263) false = box30328_16_gram23_left := by decide +kernel

private def box30328_16_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram23_run0 0 0 0 5 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram23_right : Option (Grid 12) := box30328_16_gram23_rightRows.map Grid.ofRows
private theorem box30328_16_gram23_right_eq : splitChild? row30328Orientation.signs box30328_16_gram23_run0 0 0 0 5 (79948863757263) true = box30328_16_gram23_right := by decide +kernel

private def box30328_16_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram23_left.bind (run row30328Orientation.signs 17 0xb075b073b3a2a372b052b271325053b771a5b3a2a372a17232707120721021505320))).map Grid.toRows)
private def box30328_16_gram24_run0 : Option (Grid 12) := box30328_16_gram24_run0Rows.map Grid.ofRows
private theorem box30328_16_gram24_run0_eq : (box30328_16_gram23_left.bind (run row30328Orientation.signs 17 0xb075b073b3a2a372b052b271325053b771a5b3a2a372a17232707120721021505320)) = box30328_16_gram24_run0 := by decide +kernel

private theorem box30328_16_gram24_run : box30328_16_gram23_left.bind (run row30328Orientation.signs 17 0xb075b073b3a2a372b052b271325053b771a5b3a2a372a17232707120721021505320) = box30328_16_gram24_run0 :=
  box30328_16_gram24_run0_eq

def box30328_16_gram24 : Tree 12 := .close 17 0xb075b073b3a2a372b052b271325053b771a5b3a2a372a17232707120721021505320
private theorem box30328_16_gram24_checked : box30328_16_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram23_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram24_run (by decide +kernel)

private def box30328_16_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram23_right.bind (run row30328Orientation.signs 30 0xb075b073b052b271b3a071a5b073a372a172a072b052b271a051b3a032707120721072b571a5b073a372a172a072b052b271a0513270712072102150))).map Grid.toRows)
private def box30328_16_gram25_run0 : Option (Grid 12) := box30328_16_gram25_run0Rows.map Grid.ofRows
private theorem box30328_16_gram25_run0_eq : (box30328_16_gram23_right.bind (run row30328Orientation.signs 30 0xb075b073b052b271b3a071a5b073a372a172a072b052b271a051b3a032707120721072b571a5b073a372a172a072b052b271a0513270712072102150)) = box30328_16_gram25_run0 := by decide +kernel

private theorem box30328_16_gram25_run : box30328_16_gram23_right.bind (run row30328Orientation.signs 30 0xb075b073b052b271b3a071a5b073a372a172a072b052b271a051b3a032707120721072b571a5b073a372a172a072b052b271a0513270712072102150) = box30328_16_gram25_run0 :=
  box30328_16_gram25_run0_eq

def box30328_16_gram25 : Tree 12 := .close 30 0xb075b073b052b271b3a071a5b073a372a172a072b052b271a051b3a032707120721072b571a5b073a372a172a072b052b271a0513270712072102150
private theorem box30328_16_gram25_checked : box30328_16_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram23_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram25_run (by decide +kernel)

def box30328_16_gram23 : Tree 12 := .split 10 0xb3a2a37232707120721071a572b5a1b5b2a5ba75 0 5 (79948863757263) box30328_16_gram24 box30328_16_gram25
private theorem box30328_16_gram23_checked : box30328_16_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram23_run box30328_16_gram23_left_eq box30328_16_gram23_right_eq box30328_16_gram24_checked box30328_16_gram25_checked

def box30328_16_gram15 : Tree 12 := .split 1 0x7230 5 7 (-185323202973695) box30328_16_gram16 box30328_16_gram23
private theorem box30328_16_gram15_checked : box30328_16_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram15_run box30328_16_gram15_left_eq box30328_16_gram15_right_eq box30328_16_gram16_checked box30328_16_gram23_checked

def box30328_16_gram11 : Tree 12 := .split 3 0xb052a0512150 0 7 (91492429629098) box30328_16_gram12 box30328_16_gram15
private theorem box30328_16_gram11_checked : box30328_16_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram10_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram11_run box30328_16_gram11_left_eq box30328_16_gram11_right_eq box30328_16_gram12_checked box30328_16_gram15_checked

private def box30328_16_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram10_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_16_gram26_run0 : Option (Grid 12) := box30328_16_gram26_run0Rows.map Grid.ofRows
private theorem box30328_16_gram26_run0_eq : (box30328_16_gram10_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_16_gram26_run0 := by decide +kernel

private theorem box30328_16_gram26_run : box30328_16_gram10_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_16_gram26_run0 :=
  box30328_16_gram26_run0_eq

private def box30328_16_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram26_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram26_left : Option (Grid 12) := box30328_16_gram26_leftRows.map Grid.ofRows
private theorem box30328_16_gram26_left_eq : splitChild? row30328Orientation.signs box30328_16_gram26_run0 0 0 0 7 (91492429629098) false = box30328_16_gram26_left := by decide +kernel

private def box30328_16_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram26_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram26_right : Option (Grid 12) := box30328_16_gram26_rightRows.map Grid.ofRows
private theorem box30328_16_gram26_right_eq : splitChild? row30328Orientation.signs box30328_16_gram26_run0 0 0 0 7 (91492429629098) true = box30328_16_gram26_right := by decide +kernel

private theorem box30328_16_gram27_run : box30328_16_gram26_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram26_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram26_left

private def box30328_16_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram26_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram27_left : Option (Grid 12) := box30328_16_gram27_leftRows.map Grid.ofRows
private theorem box30328_16_gram27_left_eq : splitChild? row30328Orientation.signs box30328_16_gram26_left 0 0 5 7 (-185323202973695) false = box30328_16_gram27_left := by decide +kernel

private def box30328_16_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram26_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram27_right : Option (Grid 12) := box30328_16_gram27_rightRows.map Grid.ofRows
private theorem box30328_16_gram27_right_eq : splitChild? row30328Orientation.signs box30328_16_gram26_left 0 0 5 7 (-185323202973695) true = box30328_16_gram27_right := by decide +kernel

private def box30328_16_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram27_left.bind (run row30328Orientation.signs 32 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170b31031b7a8b572b5a0726072b052b271b071b3a0ba707120721072b571a5b073b3a2a372a072b052b271a0513270a120721071a5a072712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram28_run0 : Option (Grid 12) := box30328_16_gram28_run0Rows.map Grid.ofRows
private theorem box30328_16_gram28_run0_eq : (box30328_16_gram27_left.bind (run row30328Orientation.signs 32 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170b31031b7a8b572b5a0726072b052b271b071b3a0ba707120721072b571a5b073b3a2a372a072b052b271a0513270a120721071a5a072712072b5a1b5b2a5ba75)) = box30328_16_gram28_run0 := by decide +kernel

private def box30328_16_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram28_run0.bind (run row30328Orientation.signs 32 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170))).map Grid.toRows)
private def box30328_16_gram28_run32 : Option (Grid 12) := box30328_16_gram28_run32Rows.map Grid.ofRows
private theorem box30328_16_gram28_run32_eq : (box30328_16_gram28_run0.bind (run row30328Orientation.signs 32 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170)) = box30328_16_gram28_run32 := by decide +kernel

private def box30328_16_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram28_run32.bind (run row30328Orientation.signs 32 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b86587))).map Grid.toRows)
private def box30328_16_gram28_run64 : Option (Grid 12) := box30328_16_gram28_run64Rows.map Grid.ofRows
private theorem box30328_16_gram28_run64_eq : (box30328_16_gram28_run32.bind (run row30328Orientation.signs 32 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b86587)) = box30328_16_gram28_run64 := by decide +kernel

private def box30328_16_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram28_run64.bind (run row30328Orientation.signs 7 0xa392a37293729362927197212170))).map Grid.toRows)
private def box30328_16_gram28_run96 : Option (Grid 12) := box30328_16_gram28_run96Rows.map Grid.ofRows
private theorem box30328_16_gram28_run96_eq : (box30328_16_gram28_run64.bind (run row30328Orientation.signs 7 0xa392a37293729362927197212170)) = box30328_16_gram28_run96 := by decide +kernel

private theorem box30328_16_gram28_run : box30328_16_gram27_left.bind (run row30328Orientation.signs 103 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170b31031b7a8b572b5a0726072b052b271b071b3a0ba707120721072b571a5b073b3a2a372a072b052b271a0513270a120721071a5a072712072b5a1b5b2a5ba75) = box30328_16_gram28_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170b31031b7a8b572b5a0726072b052b271b071b3a0ba707120721072b571a5b073b3a2a372a072b052b271a0513270a120721071a5a072712072b5a1b5b2a5ba75 box30328_16_gram28_run0_eq (run_from_eq row30328Orientation.signs 32 39 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170 box30328_16_gram28_run32_eq (run_from_eq row30328Orientation.signs 32 7 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b86587 box30328_16_gram28_run64_eq (box30328_16_gram28_run96_eq)))

def box30328_16_gram28 : Tree 12 := .close 103 0xa392a372937293629271972121707120927676856385728591847263865397a253829872815287328532653263b8658792a6827672638653a253825397a253828732a63276328532653263b8658792a68276865382538732a632653263b882b68653a253a372637265b05320321086baa853a672a3726072b071a6b0317053207120b2107210321053b731b72170b31031b7a8b572b5a0726072b052b271b071b3a0ba707120721072b571a5b073b3a2a372a072b052b271a0513270a120721071a5a072712072b5a1b5b2a5ba75
private theorem box30328_16_gram28_checked : box30328_16_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram27_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram28_run (by decide +kernel)

private def box30328_16_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram27_right.bind (run row30328Orientation.signs 10 0x70a5a075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_16_gram29_run0 : Option (Grid 12) := box30328_16_gram29_run0Rows.map Grid.ofRows
private theorem box30328_16_gram29_run0_eq : (box30328_16_gram27_right.bind (run row30328Orientation.signs 10 0x70a5a075a072a051721072b5a1b5b2a571a5ba75)) = box30328_16_gram29_run0 := by decide +kernel

private theorem box30328_16_gram29_run : box30328_16_gram27_right.bind (run row30328Orientation.signs 10 0x70a5a075a072a051721072b5a1b5b2a571a5ba75) = box30328_16_gram29_run0 :=
  box30328_16_gram29_run0_eq

def box30328_16_gram29 : Tree 12 := .close 10 0x70a5a075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_16_gram29_checked : box30328_16_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram27_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram29_run (by decide +kernel)

def box30328_16_gram27 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram28 box30328_16_gram29
private theorem box30328_16_gram27_checked : box30328_16_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram26_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram27_run box30328_16_gram27_left_eq box30328_16_gram27_right_eq box30328_16_gram28_checked box30328_16_gram29_checked

private def box30328_16_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram26_right.bind (run row30328Orientation.signs 3 0x712080737230))).map Grid.toRows)
private def box30328_16_gram30_run0 : Option (Grid 12) := box30328_16_gram30_run0Rows.map Grid.ofRows
private theorem box30328_16_gram30_run0_eq : (box30328_16_gram26_right.bind (run row30328Orientation.signs 3 0x712080737230)) = box30328_16_gram30_run0 := by decide +kernel

private theorem box30328_16_gram30_run : box30328_16_gram26_right.bind (run row30328Orientation.signs 3 0x712080737230) = box30328_16_gram30_run0 :=
  box30328_16_gram30_run0_eq

private def box30328_16_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram30_run0 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram30_left : Option (Grid 12) := box30328_16_gram30_leftRows.map Grid.ofRows
private theorem box30328_16_gram30_left_eq : splitChild? row30328Orientation.signs box30328_16_gram30_run0 0 0 5 7 (-185323202973695) false = box30328_16_gram30_left := by decide +kernel

private def box30328_16_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram30_run0 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram30_right : Option (Grid 12) := box30328_16_gram30_rightRows.map Grid.ofRows
private theorem box30328_16_gram30_right_eq : splitChild? row30328Orientation.signs box30328_16_gram30_run0 0 0 5 7 (-185323202973695) true = box30328_16_gram30_right := by decide +kernel

private def box30328_16_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram30_left.bind (run row30328Orientation.signs 7 0x71a5a8b572b5a1b5b2a5ba753270))).map Grid.toRows)
private def box30328_16_gram31_run0 : Option (Grid 12) := box30328_16_gram31_run0Rows.map Grid.ofRows
private theorem box30328_16_gram31_run0_eq : (box30328_16_gram30_left.bind (run row30328Orientation.signs 7 0x71a5a8b572b5a1b5b2a5ba753270)) = box30328_16_gram31_run0 := by decide +kernel

private theorem box30328_16_gram31_run : box30328_16_gram30_left.bind (run row30328Orientation.signs 7 0x71a5a8b572b5a1b5b2a5ba753270) = box30328_16_gram31_run0 :=
  box30328_16_gram31_run0_eq

private def box30328_16_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram31_run0 0 0 0 5 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram31_left : Option (Grid 12) := box30328_16_gram31_leftRows.map Grid.ofRows
private theorem box30328_16_gram31_left_eq : splitChild? row30328Orientation.signs box30328_16_gram31_run0 0 0 0 5 (103035995500932) false = box30328_16_gram31_left := by decide +kernel

private def box30328_16_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram31_run0 0 0 0 5 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram31_right : Option (Grid 12) := box30328_16_gram31_rightRows.map Grid.ofRows
private theorem box30328_16_gram31_right_eq : splitChild? row30328Orientation.signs box30328_16_gram31_run0 0 0 0 5 (103035995500932) true = box30328_16_gram31_right := by decide +kernel

private def box30328_16_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram31_left.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150))).map Grid.toRows)
private def box30328_16_gram32_run0 : Option (Grid 12) := box30328_16_gram32_run0Rows.map Grid.ofRows
private theorem box30328_16_gram32_run0_eq : (box30328_16_gram31_left.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150)) = box30328_16_gram32_run0 := by decide +kernel

private theorem box30328_16_gram32_run : box30328_16_gram31_left.bind (run row30328Orientation.signs 5 0x3120b0524251a0512150) = box30328_16_gram32_run0 :=
  box30328_16_gram32_run0_eq

private def box30328_16_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram32_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram32_left : Option (Grid 12) := box30328_16_gram32_leftRows.map Grid.ofRows
private theorem box30328_16_gram32_left_eq : splitChild? row30328Orientation.signs box30328_16_gram32_run0 0 0 0 7 (103035995500932) false = box30328_16_gram32_left := by decide +kernel

private def box30328_16_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram32_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram32_right : Option (Grid 12) := box30328_16_gram32_rightRows.map Grid.ofRows
private theorem box30328_16_gram32_right_eq : splitChild? row30328Orientation.signs box30328_16_gram32_run0 0 0 0 7 (103035995500932) true = box30328_16_gram32_right := by decide +kernel

private def box30328_16_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram32_left.bind (run row30328Orientation.signs 32 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a3726372427142318230713053203120b41074107210321086b5403165b0b250315043b853b731b7b073b3703120b31031b771a5b073b3a2a372a1726072b052b271327071207210))).map Grid.toRows)
private def box30328_16_gram33_run0 : Option (Grid 12) := box30328_16_gram33_run0Rows.map Grid.ofRows
private theorem box30328_16_gram33_run0_eq : (box30328_16_gram32_left.bind (run row30328Orientation.signs 32 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a3726372427142318230713053203120b41074107210321086b5403165b0b250315043b853b731b7b073b3703120b31031b771a5b073b3a2a372a1726072b052b271327071207210)) = box30328_16_gram33_run0 := by decide +kernel

private def box30328_16_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram33_run0.bind (run row30328Orientation.signs 24 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a372637242714231))).map Grid.toRows)
private def box30328_16_gram33_run32 : Option (Grid 12) := box30328_16_gram33_run32Rows.map Grid.ofRows
private theorem box30328_16_gram33_run32_eq : (box30328_16_gram33_run0.bind (run row30328Orientation.signs 24 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a372637242714231)) = box30328_16_gram33_run32 := by decide +kernel

private theorem box30328_16_gram33_run : box30328_16_gram32_left.bind (run row30328Orientation.signs 56 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a3726372427142318230713053203120b41074107210321086b5403165b0b250315043b853b731b7b073b3703120b31031b771a5b073b3a2a372a1726072b052b271327071207210) = box30328_16_gram33_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a3726372427142318230713053203120b41074107210321086b5403165b0b250315043b853b731b7b073b3703120b31031b771a5b073b3a2a372a1726072b052b271327071207210 box30328_16_gram33_run0_eq (box30328_16_gram33_run32_eq)

def box30328_16_gram33 : Tree 12 := .close 56 0xa28442a3428343a2a4824382a372a832a432427142317410321043b882b6a8538653a253825343a2a3726372427142318230713053203120b41074107210321086b5403165b0b250315043b853b731b7b073b3703120b31031b771a5b073b3a2a372a1726072b052b271327071207210
private theorem box30328_16_gram33_checked : box30328_16_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram32_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram33_run (by decide +kernel)

private def box30328_16_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram32_right.bind (run row30328Orientation.signs 32 0x658363727632853265325320321063b882b672b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0a1207120b210b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_16_gram34_run0 : Option (Grid 12) := box30328_16_gram34_run0Rows.map Grid.ofRows
private theorem box30328_16_gram34_run0_eq : (box30328_16_gram32_right.bind (run row30328Orientation.signs 32 0x658363727632853265325320321063b882b672b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0a1207120b210b073b3a2a372a07232707230)) = box30328_16_gram34_run0 := by decide +kernel

private def box30328_16_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram34_run0.bind (run row30328Orientation.signs 5 0x65836372763285326532))).map Grid.toRows)
private def box30328_16_gram34_run32 : Option (Grid 12) := box30328_16_gram34_run32Rows.map Grid.ofRows
private theorem box30328_16_gram34_run32_eq : (box30328_16_gram34_run0.bind (run row30328Orientation.signs 5 0x65836372763285326532)) = box30328_16_gram34_run32 := by decide +kernel

private theorem box30328_16_gram34_run : box30328_16_gram32_right.bind (run row30328Orientation.signs 37 0x658363727632853265325320321063b882b672b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0a1207120b210b073b3a2a372a07232707230) = box30328_16_gram34_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x658363727632853265325320321063b882b672b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0a1207120b210b073b3a2a372a07232707230 box30328_16_gram34_run0_eq (box30328_16_gram34_run32_eq)

def box30328_16_gram34 : Tree 12 := .close 37 0x658363727632853265325320321063b882b672b586536372635265b0b250315053203120321053b731b772b571a5b0736072b052b3a072a0a1207120b210b073b3a2a372a07232707230
private theorem box30328_16_gram34_checked : box30328_16_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram32_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram34_run (by decide +kernel)

def box30328_16_gram32 : Tree 12 := .split 5 0x3120b0524251a0512150 0 7 (103035995500932) box30328_16_gram33 box30328_16_gram34
private theorem box30328_16_gram32_checked : box30328_16_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram32_run box30328_16_gram32_left_eq box30328_16_gram32_right_eq box30328_16_gram33_checked box30328_16_gram34_checked

private def box30328_16_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram31_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_16_gram35_run0 : Option (Grid 12) := box30328_16_gram35_run0Rows.map Grid.ofRows
private theorem box30328_16_gram35_run0_eq : (box30328_16_gram31_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_16_gram35_run0 := by decide +kernel

private theorem box30328_16_gram35_run : box30328_16_gram31_right.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_16_gram35_run0 :=
  box30328_16_gram35_run0_eq

private def box30328_16_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram35_run0 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram35_left : Option (Grid 12) := box30328_16_gram35_leftRows.map Grid.ofRows
private theorem box30328_16_gram35_left_eq : splitChild? row30328Orientation.signs box30328_16_gram35_run0 0 0 0 7 (103035995500932) false = box30328_16_gram35_left := by decide +kernel

private def box30328_16_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram35_run0 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram35_right : Option (Grid 12) := box30328_16_gram35_rightRows.map Grid.ofRows
private theorem box30328_16_gram35_right_eq : splitChild? row30328Orientation.signs box30328_16_gram35_run0 0 0 0 7 (103035995500932) true = box30328_16_gram35_right := by decide +kernel

private def box30328_16_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram35_left.bind (run row30328Orientation.signs 32 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732603242314283a2538253a3726372823071305320321043b887b3b3703170b25053b731b7b073b3a0721071a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_16_gram36_run0 : Option (Grid 12) := box30328_16_gram36_run0Rows.map Grid.ofRows
private theorem box30328_16_gram36_run0_eq : (box30328_16_gram35_left.bind (run row30328Orientation.signs 32 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732603242314283a2538253a3726372823071305320321043b887b3b3703170b25053b731b7b073b3a0721071a5b073b3a2a372a172a072b052b271327071207210)) = box30328_16_gram36_run0 := by decide +kernel

private def box30328_16_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram36_run0.bind (run row30328Orientation.signs 24 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732))).map Grid.toRows)
private def box30328_16_gram36_run32 : Option (Grid 12) := box30328_16_gram36_run32Rows.map Grid.ofRows
private theorem box30328_16_gram36_run32_eq : (box30328_16_gram36_run0.bind (run row30328Orientation.signs 24 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732)) = box30328_16_gram36_run32 := by decide +kernel

private theorem box30328_16_gram36_run : box30328_16_gram35_left.bind (run row30328Orientation.signs 56 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732603242314283a2538253a3726372823071305320321043b887b3b3703170b25053b731b7b073b3a0721071a5b073b3a2a372a172a072b052b271327071207210) = box30328_16_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732603242314283a2538253a3726372823071305320321043b887b3b3703170b25053b731b7b073b3a0721071a5b073b3a2a372a172a072b052b271327071207210 box30328_16_gram36_run0_eq (box30328_16_gram36_run32_eq)

def box30328_16_gram36 : Tree 12 := .close 56 0x6341612064a963b86073a482438286726052a8328732a632a432427163b882b665837483a853865365b063b886738732603242314283a2538253a3726372823071305320321043b887b3b3703170b25053b731b7b073b3a0721071a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_16_gram36_checked : box30328_16_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram35_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram36_run (by decide +kernel)

private def box30328_16_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram35_right.bind (run row30328Orientation.signs 32 0x7632723063b8327663856583856386536372763265325320321063b88653637265b08650315063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_16_gram37_run0 : Option (Grid 12) := box30328_16_gram37_run0Rows.map Grid.ofRows
private theorem box30328_16_gram37_run0_eq : (box30328_16_gram35_right.bind (run row30328Orientation.signs 32 0x7632723063b8327663856583856386536372763265325320321063b88653637265b08650315063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230)) = box30328_16_gram37_run0 := by decide +kernel

private def box30328_16_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram37_run0.bind (run row30328Orientation.signs 17 0x7632723063b8327663856583856386536372763265325320321063b88653637265b0))).map Grid.toRows)
private def box30328_16_gram37_run32 : Option (Grid 12) := box30328_16_gram37_run32Rows.map Grid.ofRows
private theorem box30328_16_gram37_run32_eq : (box30328_16_gram37_run0.bind (run row30328Orientation.signs 17 0x7632723063b8327663856583856386536372763265325320321063b88653637265b0)) = box30328_16_gram37_run32 := by decide +kernel

private theorem box30328_16_gram37_run : box30328_16_gram35_right.bind (run row30328Orientation.signs 49 0x7632723063b8327663856583856386536372763265325320321063b88653637265b08650315063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230) = box30328_16_gram37_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x7632723063b8327663856583856386536372763265325320321063b88653637265b08650315063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230 box30328_16_gram37_run0_eq (box30328_16_gram37_run32_eq)

def box30328_16_gram37 : Tree 12 := .close 49 0x7632723063b8327663856583856386536372763265325320321063b88653637265b08650315063205320321072b531a5a3726072605265b05320b210321053b731b772b571a5b073b052b3a0a1207120b210b0738073b3a2a372a072607232707230
private theorem box30328_16_gram37_checked : box30328_16_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram37_run (by decide +kernel)

def box30328_16_gram35 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (103035995500932) box30328_16_gram36 box30328_16_gram37
private theorem box30328_16_gram35_checked : box30328_16_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram31_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram35_run box30328_16_gram35_left_eq box30328_16_gram35_right_eq box30328_16_gram36_checked box30328_16_gram37_checked

def box30328_16_gram31 : Tree 12 := .split 7 0x71a5a8b572b5a1b5b2a5ba753270 0 5 (103035995500932) box30328_16_gram32 box30328_16_gram35
private theorem box30328_16_gram31_checked : box30328_16_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram31_run box30328_16_gram31_left_eq box30328_16_gram31_right_eq box30328_16_gram32_checked box30328_16_gram35_checked

private def box30328_16_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram30_right.bind (run row30328Orientation.signs 4 0x71a5a8b5a1b5ba75))).map Grid.toRows)
private def box30328_16_gram38_run0 : Option (Grid 12) := box30328_16_gram38_run0Rows.map Grid.ofRows
private theorem box30328_16_gram38_run0_eq : (box30328_16_gram30_right.bind (run row30328Orientation.signs 4 0x71a5a8b5a1b5ba75)) = box30328_16_gram38_run0 := by decide +kernel

private theorem box30328_16_gram38_run : box30328_16_gram30_right.bind (run row30328Orientation.signs 4 0x71a5a8b5a1b5ba75) = box30328_16_gram38_run0 :=
  box30328_16_gram38_run0_eq

private def box30328_16_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram38_run0 0 0 0 5 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram38_left : Option (Grid 12) := box30328_16_gram38_leftRows.map Grid.ofRows
private theorem box30328_16_gram38_left_eq : splitChild? row30328Orientation.signs box30328_16_gram38_run0 0 0 0 5 (103035995500932) false = box30328_16_gram38_left := by decide +kernel

private def box30328_16_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram38_run0 0 0 0 5 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram38_right : Option (Grid 12) := box30328_16_gram38_rightRows.map Grid.ofRows
private theorem box30328_16_gram38_right_eq : splitChild? row30328Orientation.signs box30328_16_gram38_run0 0 0 0 5 (103035995500932) true = box30328_16_gram38_right := by decide +kernel

private def box30328_16_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram38_left.bind (run row30328Orientation.signs 32 0x705353705320321053b731b7b3a0712031207210321031b772b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150))).map Grid.toRows)
private def box30328_16_gram39_run0 : Option (Grid 12) := box30328_16_gram39_run0Rows.map Grid.ofRows
private theorem box30328_16_gram39_run0_eq : (box30328_16_gram38_left.bind (run row30328Orientation.signs 32 0x705353705320321053b731b7b3a0712031207210321031b772b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150)) = box30328_16_gram39_run0 := by decide +kernel

private theorem box30328_16_gram39_run : box30328_16_gram38_left.bind (run row30328Orientation.signs 32 0x705353705320321053b731b7b3a0712031207210321031b772b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150) = box30328_16_gram39_run0 :=
  box30328_16_gram39_run0_eq

def box30328_16_gram39 : Tree 12 := .close 32 0x705353705320321053b731b7b3a0712031207210321031b772b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150
private theorem box30328_16_gram39_checked : box30328_16_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram39_run (by decide +kernel)

private def box30328_16_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram38_right.bind (run row30328Orientation.signs 32 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a0721072b571a5b073a372a172a072b052b271b3a03270712072b5b073b3a2a372b052b271a05132707120721072b571a5a172a072b2717120312072102150))).map Grid.toRows)
private def box30328_16_gram40_run0 : Option (Grid 12) := box30328_16_gram40_run0Rows.map Grid.ofRows
private theorem box30328_16_gram40_run0_eq : (box30328_16_gram38_right.bind (run row30328Orientation.signs 32 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a0721072b571a5b073a372a172a072b052b271b3a03270712072b5b073b3a2a372b052b271a05132707120721072b571a5a172a072b2717120312072102150)) = box30328_16_gram40_run0 := by decide +kernel

private def box30328_16_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram40_run0.bind (run row30328Orientation.signs 23 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072))).map Grid.toRows)
private def box30328_16_gram40_run32 : Option (Grid 12) := box30328_16_gram40_run32Rows.map Grid.ofRows
private theorem box30328_16_gram40_run32_eq : (box30328_16_gram40_run0.bind (run row30328Orientation.signs 23 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072)) = box30328_16_gram40_run32 := by decide +kernel

private theorem box30328_16_gram40_run : box30328_16_gram38_right.bind (run row30328Orientation.signs 55 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a0721072b571a5b073a372a172a072b052b271b3a03270712072b5b073b3a2a372b052b271a05132707120721072b571a5a172a072b2717120312072102150) = box30328_16_gram40_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a0721072b571a5b073a372a172a072b052b271b3a03270712072b5b073b3a2a372b052b271a05132707120721072b571a5a172a072b2717120312072102150 box30328_16_gram40_run0_eq (box30328_16_gram40_run32_eq)

def box30328_16_gram40 : Tree 12 := .close 55 0x827676b56583875386538253725363725320321086ba87a3a853a37265b0315082305320321053b731b7b0736072b3a0721072b571a5b073a372a172a072b052b271b3a03270712072b5b073b3a2a372b052b271a05132707120721072b571a5a172a072b2717120312072102150
private theorem box30328_16_gram40_checked : box30328_16_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram40_run (by decide +kernel)

def box30328_16_gram38 : Tree 12 := .split 4 0x71a5a8b5a1b5ba75 0 5 (103035995500932) box30328_16_gram39 box30328_16_gram40
private theorem box30328_16_gram38_checked : box30328_16_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram38_run box30328_16_gram38_left_eq box30328_16_gram38_right_eq box30328_16_gram39_checked box30328_16_gram40_checked

def box30328_16_gram30 : Tree 12 := .split 3 0x712080737230 5 7 (-185323202973695) box30328_16_gram31 box30328_16_gram38
private theorem box30328_16_gram30_checked : box30328_16_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram26_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram30_run box30328_16_gram30_left_eq box30328_16_gram30_right_eq box30328_16_gram31_checked box30328_16_gram38_checked

def box30328_16_gram26 : Tree 12 := .split 2 0x31202150 0 7 (91492429629098) box30328_16_gram27 box30328_16_gram30
private theorem box30328_16_gram26_checked : box30328_16_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram10_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram26_run box30328_16_gram26_left_eq box30328_16_gram26_right_eq box30328_16_gram27_checked box30328_16_gram30_checked

def box30328_16_gram10 : Tree 12 := .split 4 0xa1b5b2a572a5ba75 0 5 (91492429629098) box30328_16_gram11 box30328_16_gram26
private theorem box30328_16_gram10_checked : box30328_16_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram10_run box30328_16_gram10_left_eq box30328_16_gram10_right_eq box30328_16_gram11_checked box30328_16_gram26_checked

private def box30328_16_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram9_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram41_run0 : Option (Grid 12) := box30328_16_gram41_run0Rows.map Grid.ofRows
private theorem box30328_16_gram41_run0_eq : (box30328_16_gram9_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_16_gram41_run0 := by decide +kernel

private theorem box30328_16_gram41_run : box30328_16_gram9_right.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_16_gram41_run0 :=
  box30328_16_gram41_run0_eq

private def box30328_16_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram41_run0 0 0 0 5 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram41_left : Option (Grid 12) := box30328_16_gram41_leftRows.map Grid.ofRows
private theorem box30328_16_gram41_left_eq : splitChild? row30328Orientation.signs box30328_16_gram41_run0 0 0 0 5 (91492429629098) false = box30328_16_gram41_left := by decide +kernel

private def box30328_16_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram41_run0 0 0 0 5 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram41_right : Option (Grid 12) := box30328_16_gram41_rightRows.map Grid.ofRows
private theorem box30328_16_gram41_right_eq : splitChild? row30328Orientation.signs box30328_16_gram41_run0 0 0 0 5 (91492429629098) true = box30328_16_gram41_right := by decide +kernel

private def box30328_16_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram41_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150))).map Grid.toRows)
private def box30328_16_gram42_run0 : Option (Grid 12) := box30328_16_gram42_run0Rows.map Grid.ofRows
private theorem box30328_16_gram42_run0_eq : (box30328_16_gram41_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150)) = box30328_16_gram42_run0 := by decide +kernel

private theorem box30328_16_gram42_run : box30328_16_gram41_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150) = box30328_16_gram42_run0 :=
  box30328_16_gram42_run0_eq

private def box30328_16_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram42_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram42_left : Option (Grid 12) := box30328_16_gram42_leftRows.map Grid.ofRows
private theorem box30328_16_gram42_left_eq : splitChild? row30328Orientation.signs box30328_16_gram42_run0 0 0 0 7 (91492429629098) false = box30328_16_gram42_left := by decide +kernel

private def box30328_16_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram42_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram42_right : Option (Grid 12) := box30328_16_gram42_rightRows.map Grid.ofRows
private theorem box30328_16_gram42_right_eq : splitChild? row30328Orientation.signs box30328_16_gram42_run0 0 0 0 7 (91492429629098) true = box30328_16_gram42_right := by decide +kernel

private def box30328_16_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram42_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7))).map Grid.toRows)
private def box30328_16_gram43_run0 : Option (Grid 12) := box30328_16_gram43_run0Rows.map Grid.ofRows
private theorem box30328_16_gram43_run0_eq : (box30328_16_gram42_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7)) = box30328_16_gram43_run0 := by decide +kernel

private theorem box30328_16_gram43_run : box30328_16_gram42_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7) = box30328_16_gram43_run0 :=
  box30328_16_gram43_run0_eq

def box30328_16_gram43 : Tree 12 := .close 3 0xb07575b0b0a7
private theorem box30328_16_gram43_checked : box30328_16_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram43_run (by decide +kernel)

private def box30328_16_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram42_right.bind (run row30328Orientation.signs 32 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7a072a05172a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230))).map Grid.toRows)
private def box30328_16_gram44_run0 : Option (Grid 12) := box30328_16_gram44_run0Rows.map Grid.ofRows
private theorem box30328_16_gram44_run0_eq : (box30328_16_gram42_right.bind (run row30328Orientation.signs 32 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7a072a05172a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230)) = box30328_16_gram44_run0 := by decide +kernel

private def box30328_16_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram44_run0.bind (run row30328Orientation.signs 18 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7))).map Grid.toRows)
private def box30328_16_gram44_run32 : Option (Grid 12) := box30328_16_gram44_run32Rows.map Grid.ofRows
private theorem box30328_16_gram44_run32_eq : (box30328_16_gram44_run0.bind (run row30328Orientation.signs 18 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7)) = box30328_16_gram44_run32 := by decide +kernel

private theorem box30328_16_gram44_run : box30328_16_gram42_right.bind (run row30328Orientation.signs 50 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7a072a05172a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230) = box30328_16_gram44_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7a072a05172a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230 box30328_16_gram44_run0_eq (box30328_16_gram44_run32_eq)

def box30328_16_gram44 : Tree 12 := .close 50 0x7052725171507120721072b5b2a771a57210a1b771a571207210a1b771a572a07120a1b7a072a05172a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230
private theorem box30328_16_gram44_checked : box30328_16_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram44_run (by decide +kernel)

def box30328_16_gram42 : Tree 12 := .split 4 0xa0b5a052b0512150 0 7 (91492429629098) box30328_16_gram43 box30328_16_gram44
private theorem box30328_16_gram42_checked : box30328_16_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram41_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram42_run box30328_16_gram42_left_eq box30328_16_gram42_right_eq box30328_16_gram43_checked box30328_16_gram44_checked

private def box30328_16_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_16_gram45_run0 : Option (Grid 12) := box30328_16_gram45_run0Rows.map Grid.ofRows
private theorem box30328_16_gram45_run0_eq : (box30328_16_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_16_gram45_run0 := by decide +kernel

private theorem box30328_16_gram45_run : box30328_16_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_16_gram45_run0 :=
  box30328_16_gram45_run0_eq

private def box30328_16_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram45_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram45_left : Option (Grid 12) := box30328_16_gram45_leftRows.map Grid.ofRows
private theorem box30328_16_gram45_left_eq : splitChild? row30328Orientation.signs box30328_16_gram45_run0 0 0 0 7 (91492429629098) false = box30328_16_gram45_left := by decide +kernel

private def box30328_16_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram45_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram45_right : Option (Grid 12) := box30328_16_gram45_rightRows.map Grid.ofRows
private theorem box30328_16_gram45_right_eq : splitChild? row30328Orientation.signs box30328_16_gram45_run0 0 0 0 7 (91492429629098) true = box30328_16_gram45_right := by decide +kernel

private theorem box30328_16_gram46_run : box30328_16_gram45_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram45_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram45_left

private def box30328_16_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram45_left 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram46_left : Option (Grid 12) := box30328_16_gram46_leftRows.map Grid.ofRows
private theorem box30328_16_gram46_left_eq : splitChild? row30328Orientation.signs box30328_16_gram45_left 0 0 5 7 (-142113432226200) false = box30328_16_gram46_left := by decide +kernel

private def box30328_16_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram45_left 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram46_right : Option (Grid 12) := box30328_16_gram46_rightRows.map Grid.ofRows
private theorem box30328_16_gram46_right_eq : splitChild? row30328Orientation.signs box30328_16_gram45_left 0 0 5 7 (-142113432226200) true = box30328_16_gram46_right := by decide +kernel

private def box30328_16_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram47_run0 : Option (Grid 12) := box30328_16_gram47_run0Rows.map Grid.ofRows
private theorem box30328_16_gram47_run0_eq : (box30328_16_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75)) = box30328_16_gram47_run0 := by decide +kernel

private theorem box30328_16_gram47_run : box30328_16_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75) = box30328_16_gram47_run0 :=
  box30328_16_gram47_run0_eq

def box30328_16_gram47 : Tree 12 := .close 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75
private theorem box30328_16_gram47_checked : box30328_16_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram47_run (by decide +kernel)

private def box30328_16_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram46_right.bind (run row30328Orientation.signs 15 0x60756572607272b17251705171507120b21065a7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_16_gram48_run0 : Option (Grid 12) := box30328_16_gram48_run0Rows.map Grid.ofRows
private theorem box30328_16_gram48_run0_eq : (box30328_16_gram46_right.bind (run row30328Orientation.signs 15 0x60756572607272b17251705171507120b21065a7b0a772b5b2a571a5ba75)) = box30328_16_gram48_run0 := by decide +kernel

private theorem box30328_16_gram48_run : box30328_16_gram46_right.bind (run row30328Orientation.signs 15 0x60756572607272b17251705171507120b21065a7b0a772b5b2a571a5ba75) = box30328_16_gram48_run0 :=
  box30328_16_gram48_run0_eq

def box30328_16_gram48 : Tree 12 := .close 15 0x60756572607272b17251705171507120b21065a7b0a772b5b2a571a5ba75
private theorem box30328_16_gram48_checked : box30328_16_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram48_run (by decide +kernel)

def box30328_16_gram46 : Tree 12 := .split 0 0x0 5 7 (-142113432226200) box30328_16_gram47 box30328_16_gram48
private theorem box30328_16_gram46_checked : box30328_16_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram46_run box30328_16_gram46_left_eq box30328_16_gram46_right_eq box30328_16_gram47_checked box30328_16_gram48_checked

private def box30328_16_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram45_right.bind (run row30328Orientation.signs 9 0xa051a1b771a5a1b771a5a1b7712072507230))).map Grid.toRows)
private def box30328_16_gram49_run0 : Option (Grid 12) := box30328_16_gram49_run0Rows.map Grid.ofRows
private theorem box30328_16_gram49_run0_eq : (box30328_16_gram45_right.bind (run row30328Orientation.signs 9 0xa051a1b771a5a1b771a5a1b7712072507230)) = box30328_16_gram49_run0 := by decide +kernel

private theorem box30328_16_gram49_run : box30328_16_gram45_right.bind (run row30328Orientation.signs 9 0xa051a1b771a5a1b771a5a1b7712072507230) = box30328_16_gram49_run0 :=
  box30328_16_gram49_run0_eq

private def box30328_16_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram49_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram49_left : Option (Grid 12) := box30328_16_gram49_leftRows.map Grid.ofRows
private theorem box30328_16_gram49_left_eq : splitChild? row30328Orientation.signs box30328_16_gram49_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram49_left := by decide +kernel

private def box30328_16_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram49_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram49_right : Option (Grid 12) := box30328_16_gram49_rightRows.map Grid.ofRows
private theorem box30328_16_gram49_right_eq : splitChild? row30328Orientation.signs box30328_16_gram49_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram49_right := by decide +kernel

private def box30328_16_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram49_left.bind (run row30328Orientation.signs 10 0x50717150712072b571a5b210b0a7a051a1b7ba75))).map Grid.toRows)
private def box30328_16_gram50_run0 : Option (Grid 12) := box30328_16_gram50_run0Rows.map Grid.ofRows
private theorem box30328_16_gram50_run0_eq : (box30328_16_gram49_left.bind (run row30328Orientation.signs 10 0x50717150712072b571a5b210b0a7a051a1b7ba75)) = box30328_16_gram50_run0 := by decide +kernel

private theorem box30328_16_gram50_run : box30328_16_gram49_left.bind (run row30328Orientation.signs 10 0x50717150712072b571a5b210b0a7a051a1b7ba75) = box30328_16_gram50_run0 :=
  box30328_16_gram50_run0_eq

def box30328_16_gram50 : Tree 12 := .close 10 0x50717150712072b571a5b210b0a7a051a1b7ba75
private theorem box30328_16_gram50_checked : box30328_16_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram50_run (by decide +kernel)

private def box30328_16_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram49_right.bind (run row30328Orientation.signs 5 0xb075b052b210b0a7ba75))).map Grid.toRows)
private def box30328_16_gram51_run0 : Option (Grid 12) := box30328_16_gram51_run0Rows.map Grid.ofRows
private theorem box30328_16_gram51_run0_eq : (box30328_16_gram49_right.bind (run row30328Orientation.signs 5 0xb075b052b210b0a7ba75)) = box30328_16_gram51_run0 := by decide +kernel

private theorem box30328_16_gram51_run : box30328_16_gram49_right.bind (run row30328Orientation.signs 5 0xb075b052b210b0a7ba75) = box30328_16_gram51_run0 :=
  box30328_16_gram51_run0_eq

def box30328_16_gram51 : Tree 12 := .close 5 0xb075b052b210b0a7ba75
private theorem box30328_16_gram51_checked : box30328_16_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram51_run (by decide +kernel)

def box30328_16_gram49 : Tree 12 := .split 9 0xa051a1b771a5a1b771a5a1b7712072507230 5 7 (-142113432226200) box30328_16_gram50 box30328_16_gram51
private theorem box30328_16_gram49_checked : box30328_16_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram49_run box30328_16_gram49_left_eq box30328_16_gram49_right_eq box30328_16_gram50_checked box30328_16_gram51_checked

def box30328_16_gram45 : Tree 12 := .split 3 0xb052a0512150 0 7 (91492429629098) box30328_16_gram46 box30328_16_gram49
private theorem box30328_16_gram45_checked : box30328_16_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram41_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram45_run box30328_16_gram45_left_eq box30328_16_gram45_right_eq box30328_16_gram46_checked box30328_16_gram49_checked

def box30328_16_gram41 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (91492429629098) box30328_16_gram42 box30328_16_gram45
private theorem box30328_16_gram41_checked : box30328_16_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram41_run box30328_16_gram41_left_eq box30328_16_gram41_right_eq box30328_16_gram42_checked box30328_16_gram45_checked

def box30328_16_gram9 : Tree 12 := .split 0 0x0 5 7 (-163718317599947) box30328_16_gram10 box30328_16_gram41
theorem box30328_16_gram9_checked : box30328_16_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram9_run box30328_16_gram9_left_eq box30328_16_gram9_right_eq box30328_16_gram10_checked box30328_16_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
