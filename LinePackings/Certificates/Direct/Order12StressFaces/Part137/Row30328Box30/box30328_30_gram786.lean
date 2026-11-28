module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_30_gram786_run : box30328_30_gram785_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram785_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram785_left

private def box30328_30_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram785_left 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram786_left : Option (Grid 12) := box30328_30_gram786_leftRows.map Grid.ofRows
private theorem box30328_30_gram786_left_eq : splitChild? row30328Orientation.signs box30328_30_gram785_left 0 0 0 7 (142149976792583) false = box30328_30_gram786_left := by decide +kernel

private def box30328_30_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram785_left 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram786_right : Option (Grid 12) := box30328_30_gram786_rightRows.map Grid.ofRows
private theorem box30328_30_gram786_right_eq : splitChild? row30328Orientation.signs box30328_30_gram785_left 0 0 0 7 (142149976792583) true = box30328_30_gram786_right := by decide +kernel

private def box30328_30_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram786_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_30_gram787_run0 : Option (Grid 12) := box30328_30_gram787_run0Rows.map Grid.ofRows
private theorem box30328_30_gram787_run0_eq : (box30328_30_gram786_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_30_gram787_run0 := by decide +kernel

private theorem box30328_30_gram787_run : box30328_30_gram786_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_30_gram787_run0 :=
  box30328_30_gram787_run0_eq

private def box30328_30_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram787_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram787_left : Option (Grid 12) := box30328_30_gram787_leftRows.map Grid.ofRows
private theorem box30328_30_gram787_left_eq : splitChild? row30328Orientation.signs box30328_30_gram787_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram787_left := by decide +kernel

private def box30328_30_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram787_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram787_right : Option (Grid 12) := box30328_30_gram787_rightRows.map Grid.ofRows
private theorem box30328_30_gram787_right_eq : splitChild? row30328Orientation.signs box30328_30_gram787_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram787_right := by decide +kernel

private def box30328_30_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram787_left.bind (run row30328Orientation.signs 5 0xb2a7b2a6a1b5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram788_run0 : Option (Grid 12) := box30328_30_gram788_run0Rows.map Grid.ofRows
private theorem box30328_30_gram788_run0_eq : (box30328_30_gram787_left.bind (run row30328Orientation.signs 5 0xb2a7b2a6a1b5b0a5ba75)) = box30328_30_gram788_run0 := by decide +kernel

private theorem box30328_30_gram788_run : box30328_30_gram787_left.bind (run row30328Orientation.signs 5 0xb2a7b2a6a1b5b0a5ba75) = box30328_30_gram788_run0 :=
  box30328_30_gram788_run0_eq

private def box30328_30_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram788_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram788_left : Option (Grid 12) := box30328_30_gram788_leftRows.map Grid.ofRows
private theorem box30328_30_gram788_left_eq : splitChild? row30328Orientation.signs box30328_30_gram788_run0 0 0 0 5 (130922616308685) false = box30328_30_gram788_left := by decide +kernel

private def box30328_30_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram788_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram788_right : Option (Grid 12) := box30328_30_gram788_rightRows.map Grid.ofRows
private theorem box30328_30_gram788_right_eq : splitChild? row30328Orientation.signs box30328_30_gram788_run0 0 0 0 5 (130922616308685) true = box30328_30_gram788_right := by decide +kernel

private def box30328_30_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram788_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_30_gram789_run0 : Option (Grid 12) := box30328_30_gram789_run0Rows.map Grid.ofRows
private theorem box30328_30_gram789_run0_eq : (box30328_30_gram788_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_30_gram789_run0 := by decide +kernel

private theorem box30328_30_gram789_run : box30328_30_gram788_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_30_gram789_run0 :=
  box30328_30_gram789_run0_eq

private def box30328_30_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram789_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram789_left : Option (Grid 12) := box30328_30_gram789_leftRows.map Grid.ofRows
private theorem box30328_30_gram789_left_eq : splitChild? row30328Orientation.signs box30328_30_gram789_run0 0 0 0 7 (130922616308685) false = box30328_30_gram789_left := by decide +kernel

private def box30328_30_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram789_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram789_right : Option (Grid 12) := box30328_30_gram789_rightRows.map Grid.ofRows
private theorem box30328_30_gram789_right_eq : splitChild? row30328Orientation.signs box30328_30_gram789_run0 0 0 0 7 (130922616308685) true = box30328_30_gram789_right := by decide +kernel

private def box30328_30_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram789_left.bind (run row30328Orientation.signs 32 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b0733172a072b3a072a03210a3723172a072b05272a0b2103210b0733172a072b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120))).map Grid.toRows)
private def box30328_30_gram790_run0 : Option (Grid 12) := box30328_30_gram790_run0Rows.map Grid.ofRows
private theorem box30328_30_gram790_run0_eq : (box30328_30_gram789_left.bind (run row30328Orientation.signs 32 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b0733172a072b3a072a03210a3723172a072b05272a0b2103210b0733172a072b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120)) = box30328_30_gram790_run0 := by decide +kernel

private def box30328_30_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram790_run0.bind (run row30328Orientation.signs 26 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b073))).map Grid.toRows)
private def box30328_30_gram790_run32 : Option (Grid 12) := box30328_30_gram790_run32Rows.map Grid.ofRows
private theorem box30328_30_gram790_run32_eq : (box30328_30_gram790_run0.bind (run row30328Orientation.signs 26 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b073)) = box30328_30_gram790_run32 := by decide +kernel

private theorem box30328_30_gram790_run : box30328_30_gram789_left.bind (run row30328Orientation.signs 58 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b0733172a072b3a072a03210a3723172a072b05272a0b2103210b0733172a072b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120) = box30328_30_gram790_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b0733172a072b3a072a03210a3723172a072b05272a0b2103210b0733172a072b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120 box30328_30_gram790_run0_eq (box30328_30_gram790_run32_eq)

private def box30328_30_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram790_run32 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram790_left : Option (Grid 12) := box30328_30_gram790_leftRows.map Grid.ofRows
private theorem box30328_30_gram790_left_eq : splitChild? row30328Orientation.signs box30328_30_gram790_run32 0 0 5 7 (-159934907026389) false = box30328_30_gram790_left := by decide +kernel

private def box30328_30_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram790_run32 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram790_right : Option (Grid 12) := box30328_30_gram790_rightRows.map Grid.ofRows
private theorem box30328_30_gram790_right_eq : splitChild? row30328Orientation.signs box30328_30_gram790_run32 0 0 5 7 (-159934907026389) true = box30328_30_gram790_right := by decide +kernel

private def box30328_30_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram790_left.bind (run row30328Orientation.signs 32 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073a85386538053a67265723172b052605265b0b3a072a0865082305310321063b8a8b753b731b7b2a7a2b5b1a571a5ba75a175b073807387536572b3a08650b250))).map Grid.toRows)
private def box30328_30_gram791_run0 : Option (Grid 12) := box30328_30_gram791_run0Rows.map Grid.ofRows
private theorem box30328_30_gram791_run0_eq : (box30328_30_gram790_left.bind (run row30328Orientation.signs 32 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073a85386538053a67265723172b052605265b0b3a072a0865082305310321063b8a8b753b731b7b2a7a2b5b1a571a5ba75a175b073807387536572b3a08650b250)) = box30328_30_gram791_run0 := by decide +kernel

private def box30328_30_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram791_run0.bind (run row30328Orientation.signs 31 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073))).map Grid.toRows)
private def box30328_30_gram791_run32 : Option (Grid 12) := box30328_30_gram791_run32Rows.map Grid.ofRows
private theorem box30328_30_gram791_run32_eq : (box30328_30_gram791_run0.bind (run row30328Orientation.signs 31 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073)) = box30328_30_gram791_run32 := by decide +kernel

private theorem box30328_30_gram791_run : box30328_30_gram790_left.bind (run row30328Orientation.signs 63 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073a85386538053a67265723172b052605265b0b3a072a0865082305310321063b8a8b753b731b7b2a7a2b5b1a571a5ba75a175b073807387536572b3a08650b250) = box30328_30_gram791_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073a85386538053a67265723172b052605265b0b3a072a0865082305310321063b8a8b753b731b7b2a7a2b5b1a571a5ba75a175b073807387536572b3a08650b250 box30328_30_gram791_run0_eq (box30328_30_gram791_run32_eq)

def box30328_30_gram791 : Tree 12 := .close 63 0x8765658385635382637032707260825087307630652063b8827672b56073805380526052873286b086a0b250825087305320321063b853b782b680b6b073a85386538053a67265723172b052605265b0b3a072a0865082305310321063b8a8b753b731b7b2a7a2b5b1a571a5ba75a175b073807387536572b3a08650b250
private theorem box30328_30_gram791_checked : box30328_30_gram791.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram790_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram791_run (by decide +kernel)

private def box30328_30_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram790_right.bind (run row30328Orientation.signs 21 0x765353626532321063b8b37565838653637231505320321063b853b731b7b3a7b1a571a5ba75a1758650))).map Grid.toRows)
private def box30328_30_gram792_run0 : Option (Grid 12) := box30328_30_gram792_run0Rows.map Grid.ofRows
private theorem box30328_30_gram792_run0_eq : (box30328_30_gram790_right.bind (run row30328Orientation.signs 21 0x765353626532321063b8b37565838653637231505320321063b853b731b7b3a7b1a571a5ba75a1758650)) = box30328_30_gram792_run0 := by decide +kernel

private theorem box30328_30_gram792_run : box30328_30_gram790_right.bind (run row30328Orientation.signs 21 0x765353626532321063b8b37565838653637231505320321063b853b731b7b3a7b1a571a5ba75a1758650) = box30328_30_gram792_run0 :=
  box30328_30_gram792_run0_eq

def box30328_30_gram792 : Tree 12 := .close 21 0x765353626532321063b8b37565838653637231505320321063b853b731b7b3a7b1a571a5ba75a1758650
private theorem box30328_30_gram792_checked : box30328_30_gram792.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram790_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram792_run (by decide +kernel)

def box30328_30_gram790 : Tree 12 := .split 58 0xb07380738753a37265b0b3a05310321053b7b07365723172a072b3a072a06370a37232103172a0726072b05272a0b2103210b0733172a072b3a072a03210a3723172a072b05272a0b2103210b0733172a072b3a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120 5 7 (-159934907026389) box30328_30_gram791 box30328_30_gram792
private theorem box30328_30_gram790_checked : box30328_30_gram790.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram789_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram790_run box30328_30_gram790_left_eq box30328_30_gram790_right_eq box30328_30_gram791_checked box30328_30_gram792_checked

private def box30328_30_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram789_right.bind (run row30328Orientation.signs 32 0x7063605263b86583865365b0b3a063705320321063b853b7b073a37231726052b3a072a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230))).map Grid.toRows)
private def box30328_30_gram793_run0 : Option (Grid 12) := box30328_30_gram793_run0Rows.map Grid.ofRows
private theorem box30328_30_gram793_run0_eq : (box30328_30_gram789_right.bind (run row30328Orientation.signs 32 0x7063605263b86583865365b0b3a063705320321063b853b7b073a37231726052b3a072a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230)) = box30328_30_gram793_run0 := by decide +kernel

private def box30328_30_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram793_run0.bind (run row30328Orientation.signs 6 0x7063605263b86583865365b0))).map Grid.toRows)
private def box30328_30_gram793_run32 : Option (Grid 12) := box30328_30_gram793_run32Rows.map Grid.ofRows
private theorem box30328_30_gram793_run32_eq : (box30328_30_gram793_run0.bind (run row30328Orientation.signs 6 0x7063605263b86583865365b0)) = box30328_30_gram793_run32 := by decide +kernel

private theorem box30328_30_gram793_run : box30328_30_gram789_right.bind (run row30328Orientation.signs 38 0x7063605263b86583865365b0b3a063705320321063b853b7b073a37231726052b3a072a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230) = box30328_30_gram793_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7063605263b86583865365b0b3a063705320321063b853b7b073a37231726052b3a072a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230 box30328_30_gram793_run0_eq (box30328_30_gram793_run32_eq)

def box30328_30_gram793 : Tree 12 := .close 38 0x7063605263b86583865365b0b3a063705320321063b853b7b073a37231726052b3a072a0865071a56572a372a172a072b052605272a0a1207120b210b2a7b0a5a07380736572327072507230
private theorem box30328_30_gram793_checked : box30328_30_gram793.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram789_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram793_run (by decide +kernel)

def box30328_30_gram789 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (130922616308685) box30328_30_gram790 box30328_30_gram793
private theorem box30328_30_gram789_checked : box30328_30_gram789.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram788_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram789_run box30328_30_gram789_left_eq box30328_30_gram789_right_eq box30328_30_gram790_checked box30328_30_gram793_checked

private def box30328_30_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram788_right.bind (run row30328Orientation.signs 3 0xb2a6a6722150))).map Grid.toRows)
private def box30328_30_gram794_run0 : Option (Grid 12) := box30328_30_gram794_run0Rows.map Grid.ofRows
private theorem box30328_30_gram794_run0_eq : (box30328_30_gram788_right.bind (run row30328Orientation.signs 3 0xb2a6a6722150)) = box30328_30_gram794_run0 := by decide +kernel

private theorem box30328_30_gram794_run : box30328_30_gram788_right.bind (run row30328Orientation.signs 3 0xb2a6a6722150) = box30328_30_gram794_run0 :=
  box30328_30_gram794_run0_eq

private def box30328_30_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram794_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram794_left : Option (Grid 12) := box30328_30_gram794_leftRows.map Grid.ofRows
private theorem box30328_30_gram794_left_eq : splitChild? row30328Orientation.signs box30328_30_gram794_run0 0 0 0 7 (130922616308685) false = box30328_30_gram794_left := by decide +kernel

private def box30328_30_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram794_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram794_right : Option (Grid 12) := box30328_30_gram794_rightRows.map Grid.ofRows
private theorem box30328_30_gram794_right_eq : splitChild? row30328Orientation.signs box30328_30_gram794_run0 0 0 0 7 (130922616308685) true = box30328_30_gram794_right := by decide +kernel

private def box30328_30_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram794_left.bind (run row30328Orientation.signs 32 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172a072b3a0a6726572a372b052b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a072b052b2a072a03270a072b05272a0a072725071203120))).map Grid.toRows)
private def box30328_30_gram795_run0 : Option (Grid 12) := box30328_30_gram795_run0Rows.map Grid.ofRows
private theorem box30328_30_gram795_run0_eq : (box30328_30_gram794_left.bind (run row30328Orientation.signs 32 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172a072b3a0a6726572a372b052b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a072b052b2a072a03270a072b05272a0a072725071203120)) = box30328_30_gram795_run0 := by decide +kernel

private def box30328_30_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram795_run0.bind (run row30328Orientation.signs 25 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172))).map Grid.toRows)
private def box30328_30_gram795_run32 : Option (Grid 12) := box30328_30_gram795_run32Rows.map Grid.ofRows
private theorem box30328_30_gram795_run32_eq : (box30328_30_gram795_run0.bind (run row30328Orientation.signs 25 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172)) = box30328_30_gram795_run32 := by decide +kernel

private theorem box30328_30_gram795_run : box30328_30_gram794_left.bind (run row30328Orientation.signs 57 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172a072b3a0a6726572a372b052b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a072b052b2a072a03270a072b05272a0a072725071203120) = box30328_30_gram795_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172a072b3a0a6726572a372b052b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a072b052b2a072a03270a072b05272a0a072725071203120 box30328_30_gram795_run0_eq (box30328_30_gram795_run32_eq)

private def box30328_30_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram795_run32 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram795_left : Option (Grid 12) := box30328_30_gram795_leftRows.map Grid.ofRows
private theorem box30328_30_gram795_left_eq : splitChild? row30328Orientation.signs box30328_30_gram795_run32 0 0 5 7 (-159934907026389) false = box30328_30_gram795_left := by decide +kernel

private def box30328_30_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram795_run32 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram795_right : Option (Grid 12) := box30328_30_gram795_rightRows.map Grid.ofRows
private theorem box30328_30_gram795_right_eq : splitChild? row30328Orientation.signs box30328_30_gram795_run32 0 0 5 7 (-159934907026389) true = box30328_30_gram795_right := by decide +kernel

private def box30328_30_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram795_left.bind (run row30328Orientation.signs 32 0x763063b86073605286b08670b370873063b880b665838073875386a06370531063b853b7a0b58073a85387533172b052605286a0b3a0b2a0a8b753b7b2a7a0b571a5b0a5ba758073a8538753a6726572a372a1727250))).map Grid.toRows)
private def box30328_30_gram796_run0 : Option (Grid 12) := box30328_30_gram796_run0Rows.map Grid.ofRows
private theorem box30328_30_gram796_run0_eq : (box30328_30_gram795_left.bind (run row30328Orientation.signs 32 0x763063b86073605286b08670b370873063b880b665838073875386a06370531063b853b7a0b58073a85387533172b052605286a0b3a0b2a0a8b753b7b2a7a0b571a5b0a5ba758073a8538753a6726572a372a1727250)) = box30328_30_gram796_run0 := by decide +kernel

private def box30328_30_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram796_run0.bind (run row30328Orientation.signs 11 0x763063b86073605286b08670b370873063b880b66583))).map Grid.toRows)
private def box30328_30_gram796_run32 : Option (Grid 12) := box30328_30_gram796_run32Rows.map Grid.ofRows
private theorem box30328_30_gram796_run32_eq : (box30328_30_gram796_run0.bind (run row30328Orientation.signs 11 0x763063b86073605286b08670b370873063b880b66583)) = box30328_30_gram796_run32 := by decide +kernel

private theorem box30328_30_gram796_run : box30328_30_gram795_left.bind (run row30328Orientation.signs 43 0x763063b86073605286b08670b370873063b880b665838073875386a06370531063b853b7a0b58073a85387533172b052605286a0b3a0b2a0a8b753b7b2a7a0b571a5b0a5ba758073a8538753a6726572a372a1727250) = box30328_30_gram796_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b86073605286b08670b370873063b880b665838073875386a06370531063b853b7a0b58073a85387533172b052605286a0b3a0b2a0a8b753b7b2a7a0b571a5b0a5ba758073a8538753a6726572a372a1727250 box30328_30_gram796_run0_eq (box30328_30_gram796_run32_eq)

def box30328_30_gram796 : Tree 12 := .close 43 0x763063b86073605286b08670b370873063b880b665838073875386a06370531063b853b7a0b58073a85387533172b052605286a0b3a0b2a0a8b753b7b2a7a0b571a5b0a5ba758073a8538753a6726572a372a1727250
private theorem box30328_30_gram796_checked : box30328_30_gram796.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram795_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram796_run (by decide +kernel)

private def box30328_30_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram795_right.bind (run row30328Orientation.signs 32 0x6583856386535382637276326532321063b853b782b6865365b086a0b3a031708250823071305310b21063b8a8b7a3b753b78673b0738073a85387533172b052b3a0b2a032a0a3b753b765a7b3a7b2a771a5ba75b073b052b3a0b2a0))).map Grid.toRows)
private def box30328_30_gram797_run0 : Option (Grid 12) := box30328_30_gram797_run0Rows.map Grid.ofRows
private theorem box30328_30_gram797_run0_eq : (box30328_30_gram795_right.bind (run row30328Orientation.signs 32 0x6583856386535382637276326532321063b853b782b6865365b086a0b3a031708250823071305310b21063b8a8b7a3b753b78673b0738073a85387533172b052b3a0b2a032a0a3b753b765a7b3a7b2a771a5ba75b073b052b3a0b2a0)) = box30328_30_gram797_run0 := by decide +kernel

private def box30328_30_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram797_run0.bind (run row30328Orientation.signs 14 0x6583856386535382637276326532321063b853b782b6865365b086a0))).map Grid.toRows)
private def box30328_30_gram797_run32 : Option (Grid 12) := box30328_30_gram797_run32Rows.map Grid.ofRows
private theorem box30328_30_gram797_run32_eq : (box30328_30_gram797_run0.bind (run row30328Orientation.signs 14 0x6583856386535382637276326532321063b853b782b6865365b086a0)) = box30328_30_gram797_run32 := by decide +kernel

private theorem box30328_30_gram797_run : box30328_30_gram795_right.bind (run row30328Orientation.signs 46 0x6583856386535382637276326532321063b853b782b6865365b086a0b3a031708250823071305310b21063b8a8b7a3b753b78673b0738073a85387533172b052b3a0b2a032a0a3b753b765a7b3a7b2a771a5ba75b073b052b3a0b2a0) = box30328_30_gram797_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6583856386535382637276326532321063b853b782b6865365b086a0b3a031708250823071305310b21063b8a8b7a3b753b78673b0738073a85387533172b052b3a0b2a032a0a3b753b765a7b3a7b2a771a5ba75b073b052b3a0b2a0 box30328_30_gram797_run0_eq (box30328_30_gram797_run32_eq)

def box30328_30_gram797 : Tree 12 := .close 46 0x6583856386535382637276326532321063b853b782b6865365b086a0b3a031708250823071305310b21063b8a8b7a3b753b78673b0738073a85387533172b052b3a0b2a032a0a3b753b765a7b3a7b2a771a5ba75b073b052b3a0b2a0
private theorem box30328_30_gram797_checked : box30328_30_gram797.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram795_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram797_run (by decide +kernel)

def box30328_30_gram795 : Tree 12 := .split 57 0x53b7b073b052b3a0b2a05310b073a3723172b052b3a0b2a032a06370a372a172a072b0526052b2a072a032a071a5b073a172a072b3a0a6726572a372b052b2a072a032a071a5b073a372a172a072b052b3a0b2a072a032a0a372a072b052b2a072a03270a072b05272a0a072725071203120 5 7 (-159934907026389) box30328_30_gram796 box30328_30_gram797
private theorem box30328_30_gram795_checked : box30328_30_gram795.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram794_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram795_run box30328_30_gram795_left_eq box30328_30_gram795_right_eq box30328_30_gram796_checked box30328_30_gram797_checked

private def box30328_30_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram794_right.bind (run row30328Orientation.signs 32 0x80b680736073b052605287b0b2a086706370873063b880b680736572a072b052605287b0b3a0b2a072a0865080736572a372a072b052605287b065a072a0b2a7b0a5a07380736572a0726072327072507230))).map Grid.toRows)
private def box30328_30_gram798_run0 : Option (Grid 12) := box30328_30_gram798_run0Rows.map Grid.ofRows
private theorem box30328_30_gram798_run0_eq : (box30328_30_gram794_right.bind (run row30328Orientation.signs 32 0x80b680736073b052605287b0b2a086706370873063b880b680736572a072b052605287b0b3a0b2a072a0865080736572a372a072b052605287b065a072a0b2a7b0a5a07380736572a0726072327072507230)) = box30328_30_gram798_run0 := by decide +kernel

private def box30328_30_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram798_run0.bind (run row30328Orientation.signs 9 0x80b680736073b052605287b0b2a086706370))).map Grid.toRows)
private def box30328_30_gram798_run32 : Option (Grid 12) := box30328_30_gram798_run32Rows.map Grid.ofRows
private theorem box30328_30_gram798_run32_eq : (box30328_30_gram798_run0.bind (run row30328Orientation.signs 9 0x80b680736073b052605287b0b2a086706370)) = box30328_30_gram798_run32 := by decide +kernel

private theorem box30328_30_gram798_run : box30328_30_gram794_right.bind (run row30328Orientation.signs 41 0x80b680736073b052605287b0b2a086706370873063b880b680736572a072b052605287b0b3a0b2a072a0865080736572a372a072b052605287b065a072a0b2a7b0a5a07380736572a0726072327072507230) = box30328_30_gram798_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x80b680736073b052605287b0b2a086706370873063b880b680736572a072b052605287b0b3a0b2a072a0865080736572a372a072b052605287b065a072a0b2a7b0a5a07380736572a0726072327072507230 box30328_30_gram798_run0_eq (box30328_30_gram798_run32_eq)

def box30328_30_gram798 : Tree 12 := .close 41 0x80b680736073b052605287b0b2a086706370873063b880b680736572a072b052605287b0b3a0b2a072a0865080736572a372a072b052605287b065a072a0b2a7b0a5a07380736572a0726072327072507230
private theorem box30328_30_gram798_checked : box30328_30_gram798.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram794_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram798_run (by decide +kernel)

def box30328_30_gram794 : Tree 12 := .split 3 0xb2a6a6722150 0 7 (130922616308685) box30328_30_gram795 box30328_30_gram798
private theorem box30328_30_gram794_checked : box30328_30_gram794.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram788_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram794_run box30328_30_gram794_left_eq box30328_30_gram794_right_eq box30328_30_gram795_checked box30328_30_gram798_checked

def box30328_30_gram788 : Tree 12 := .split 5 0xb2a7b2a6a1b5b0a5ba75 0 5 (130922616308685) box30328_30_gram789 box30328_30_gram794
private theorem box30328_30_gram788_checked : box30328_30_gram788.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram787_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram788_run box30328_30_gram788_left_eq box30328_30_gram788_right_eq box30328_30_gram789_checked box30328_30_gram794_checked

private def box30328_30_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram787_right.bind (run row30328Orientation.signs 5 0xa8b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_30_gram799_run0 : Option (Grid 12) := box30328_30_gram799_run0Rows.map Grid.ofRows
private theorem box30328_30_gram799_run0_eq : (box30328_30_gram787_right.bind (run row30328Orientation.signs 5 0xa8b765a7b2a687b5ba75)) = box30328_30_gram799_run0 := by decide +kernel

private theorem box30328_30_gram799_run : box30328_30_gram787_right.bind (run row30328Orientation.signs 5 0xa8b765a7b2a687b5ba75) = box30328_30_gram799_run0 :=
  box30328_30_gram799_run0_eq

private def box30328_30_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram799_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram799_left : Option (Grid 12) := box30328_30_gram799_leftRows.map Grid.ofRows
private theorem box30328_30_gram799_left_eq : splitChild? row30328Orientation.signs box30328_30_gram799_run0 0 0 0 5 (130922616308685) false = box30328_30_gram799_left := by decide +kernel

private def box30328_30_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram799_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram799_right : Option (Grid 12) := box30328_30_gram799_rightRows.map Grid.ofRows
private theorem box30328_30_gram799_right_eq : splitChild? row30328Orientation.signs box30328_30_gram799_run0 0 0 0 5 (130922616308685) true = box30328_30_gram799_right := by decide +kernel

private def box30328_30_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram799_left.bind (run row30328Orientation.signs 7 0x71a5a1b7a0b571203120b0522150))).map Grid.toRows)
private def box30328_30_gram800_run0 : Option (Grid 12) := box30328_30_gram800_run0Rows.map Grid.ofRows
private theorem box30328_30_gram800_run0_eq : (box30328_30_gram799_left.bind (run row30328Orientation.signs 7 0x71a5a1b7a0b571203120b0522150)) = box30328_30_gram800_run0 := by decide +kernel

private theorem box30328_30_gram800_run : box30328_30_gram799_left.bind (run row30328Orientation.signs 7 0x71a5a1b7a0b571203120b0522150) = box30328_30_gram800_run0 :=
  box30328_30_gram800_run0_eq

private def box30328_30_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram800_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram800_left : Option (Grid 12) := box30328_30_gram800_leftRows.map Grid.ofRows
private theorem box30328_30_gram800_left_eq : splitChild? row30328Orientation.signs box30328_30_gram800_run0 0 0 0 7 (130922616308685) false = box30328_30_gram800_left := by decide +kernel

private def box30328_30_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram800_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram800_right : Option (Grid 12) := box30328_30_gram800_rightRows.map Grid.ofRows
private theorem box30328_30_gram800_right_eq : splitChild? row30328Orientation.signs box30328_30_gram800_run0 0 0 0 7 (130922616308685) true = box30328_30_gram800_right := by decide +kernel

private def box30328_30_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram800_left.bind (run row30328Orientation.signs 32 0x82b7b2867286827686756583875386538253637265b072a0537082305320321063b853b731b7b3a5b073a372a0726072b3a072a05310321053a7a2b58675a3723172a072b0523270b2107210b3a7b0a7b1a571a5a175a17272a07120))).map Grid.toRows)
private def box30328_30_gram801_run0 : Option (Grid 12) := box30328_30_gram801_run0Rows.map Grid.ofRows
private theorem box30328_30_gram801_run0_eq : (box30328_30_gram800_left.bind (run row30328Orientation.signs 32 0x82b7b2867286827686756583875386538253637265b072a0537082305320321063b853b731b7b3a5b073a372a0726072b3a072a05310321053a7a2b58675a3723172a072b0523270b2107210b3a7b0a7b1a571a5a175a17272a07120)) = box30328_30_gram801_run0 := by decide +kernel

private def box30328_30_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram801_run0.bind (run row30328Orientation.signs 14 0x82b7b2867286827686756583875386538253637265b072a053708230))).map Grid.toRows)
private def box30328_30_gram801_run32 : Option (Grid 12) := box30328_30_gram801_run32Rows.map Grid.ofRows
private theorem box30328_30_gram801_run32_eq : (box30328_30_gram801_run0.bind (run row30328Orientation.signs 14 0x82b7b2867286827686756583875386538253637265b072a053708230)) = box30328_30_gram801_run32 := by decide +kernel

private theorem box30328_30_gram801_run : box30328_30_gram800_left.bind (run row30328Orientation.signs 46 0x82b7b2867286827686756583875386538253637265b072a0537082305320321063b853b731b7b3a5b073a372a0726072b3a072a05310321053a7a2b58675a3723172a072b0523270b2107210b3a7b0a7b1a571a5a175a17272a07120) = box30328_30_gram801_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x82b7b2867286827686756583875386538253637265b072a0537082305320321063b853b731b7b3a5b073a372a0726072b3a072a05310321053a7a2b58675a3723172a072b0523270b2107210b3a7b0a7b1a571a5a175a17272a07120 box30328_30_gram801_run0_eq (box30328_30_gram801_run32_eq)

def box30328_30_gram801 : Tree 12 := .close 46 0x82b7b2867286827686756583875386538253637265b072a0537082305320321063b853b731b7b3a5b073a372a0726072b3a072a05310321053a7a2b58675a3723172a072b0523270b2107210b3a7b0a7b1a571a5a175a17272a07120
private theorem box30328_30_gram801_checked : box30328_30_gram801.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram800_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram801_run (by decide +kernel)

private def box30328_30_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram800_right.bind (run row30328Orientation.signs 32 0x6583856386536372763265325320321063b853b7b3a03170865031b7b3a5b1a571a5a1756572a372a172a0726072b05272a032705320a1207120b210b3a753a7b2a7b0a772a6a0738073a672a372a07232707230))).map Grid.toRows)
private def box30328_30_gram802_run0 : Option (Grid 12) := box30328_30_gram802_run0Rows.map Grid.ofRows
private theorem box30328_30_gram802_run0_eq : (box30328_30_gram800_right.bind (run row30328Orientation.signs 32 0x6583856386536372763265325320321063b853b7b3a03170865031b7b3a5b1a571a5a1756572a372a172a0726072b05272a032705320a1207120b210b3a753a7b2a7b0a772a6a0738073a672a372a07232707230)) = box30328_30_gram802_run0 := by decide +kernel

private def box30328_30_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram802_run0.bind (run row30328Orientation.signs 10 0x6583856386536372763265325320321063b853b7))).map Grid.toRows)
private def box30328_30_gram802_run32 : Option (Grid 12) := box30328_30_gram802_run32Rows.map Grid.ofRows
private theorem box30328_30_gram802_run32_eq : (box30328_30_gram802_run0.bind (run row30328Orientation.signs 10 0x6583856386536372763265325320321063b853b7)) = box30328_30_gram802_run32 := by decide +kernel

private theorem box30328_30_gram802_run : box30328_30_gram800_right.bind (run row30328Orientation.signs 42 0x6583856386536372763265325320321063b853b7b3a03170865031b7b3a5b1a571a5a1756572a372a172a0726072b05272a032705320a1207120b210b3a753a7b2a7b0a772a6a0738073a672a372a07232707230) = box30328_30_gram802_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x6583856386536372763265325320321063b853b7b3a03170865031b7b3a5b1a571a5a1756572a372a172a0726072b05272a032705320a1207120b210b3a753a7b2a7b0a772a6a0738073a672a372a07232707230 box30328_30_gram802_run0_eq (box30328_30_gram802_run32_eq)

def box30328_30_gram802 : Tree 12 := .close 42 0x6583856386536372763265325320321063b853b7b3a03170865031b7b3a5b1a571a5a1756572a372a172a0726072b05272a032705320a1207120b210b3a753a7b2a7b0a772a6a0738073a672a372a07232707230
private theorem box30328_30_gram802_checked : box30328_30_gram802.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram800_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram802_run (by decide +kernel)

def box30328_30_gram800 : Tree 12 := .split 7 0x71a5a1b7a0b571203120b0522150 0 7 (130922616308685) box30328_30_gram801 box30328_30_gram802
private theorem box30328_30_gram800_checked : box30328_30_gram800.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram799_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram800_run box30328_30_gram800_left_eq box30328_30_gram800_right_eq box30328_30_gram801_checked box30328_30_gram802_checked

private def box30328_30_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram799_right.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150))).map Grid.toRows)
private def box30328_30_gram803_run0 : Option (Grid 12) := box30328_30_gram803_run0Rows.map Grid.ofRows
private theorem box30328_30_gram803_run0_eq : (box30328_30_gram799_right.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150)) = box30328_30_gram803_run0 := by decide +kernel

private theorem box30328_30_gram803_run : box30328_30_gram799_right.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150) = box30328_30_gram803_run0 :=
  box30328_30_gram803_run0_eq

private def box30328_30_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram803_run0 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram803_left : Option (Grid 12) := box30328_30_gram803_leftRows.map Grid.ofRows
private theorem box30328_30_gram803_left_eq : splitChild? row30328Orientation.signs box30328_30_gram803_run0 0 0 0 7 (130922616308685) false = box30328_30_gram803_left := by decide +kernel

private def box30328_30_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram803_run0 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram803_right : Option (Grid 12) := box30328_30_gram803_rightRows.map Grid.ofRows
private theorem box30328_30_gram803_right_eq : splitChild? row30328Orientation.signs box30328_30_gram803_run0 0 0 0 7 (130922616308685) true = box30328_30_gram803_right := by decide +kernel

private def box30328_30_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram803_left.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a072a05310b2103210a2b58675b073a3723172a072b052b3a072a032a0b210b1a571a5a1756572a372a172a07272a032703120b3a7b0a771a5a172a07272a07120))).map Grid.toRows)
private def box30328_30_gram804_run0 : Option (Grid 12) := box30328_30_gram804_run0Rows.map Grid.ofRows
private theorem box30328_30_gram804_run0_eq : (box30328_30_gram803_left.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a072a05310b2103210a2b58675b073a3723172a072b052b3a072a032a0b210b1a571a5a1756572a372a172a07272a032703120b3a7b0a771a5a172a07272a07120)) = box30328_30_gram804_run0 := by decide +kernel

private def box30328_30_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram804_run0.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a0))).map Grid.toRows)
private def box30328_30_gram804_run32 : Option (Grid 12) := box30328_30_gram804_run32Rows.map Grid.ofRows
private theorem box30328_30_gram804_run32_eq : (box30328_30_gram804_run0.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a0)) = box30328_30_gram804_run32 := by decide +kernel

private def box30328_30_gram804_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram804_run32.bind (run row30328Orientation.signs 1 0x6532))).map Grid.toRows)
private def box30328_30_gram804_run64 : Option (Grid 12) := box30328_30_gram804_run64Rows.map Grid.ofRows
private theorem box30328_30_gram804_run64_eq : (box30328_30_gram804_run32.bind (run row30328Orientation.signs 1 0x6532)) = box30328_30_gram804_run64 := by decide +kernel

private theorem box30328_30_gram804_run : box30328_30_gram803_left.bind (run row30328Orientation.signs 65 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a072a05310b2103210a2b58675b073a3723172a072b052b3a072a032a0b210b1a571a5a1756572a372a172a07272a032703120b3a7b0a771a5a172a07272a07120) = box30328_30_gram804_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a072a05310b2103210a2b58675b073a3723172a072b052b3a072a032a0b210b1a571a5a1756572a372a172a07272a032703120b3a7b0a771a5a172a07272a07120 box30328_30_gram804_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a0 box30328_30_gram804_run32_eq (box30328_30_gram804_run64_eq))

def box30328_30_gram804 : Tree 12 := .close 65 0x6532321063b865838653637265b086a072a0315063b853b78673b073a8538753a253a3726372a0726072b35272a05310321063b8a8b78753317053b7a2b53172b3a072a05310b2103210a2b58675b073a3723172a072b052b3a072a032a0b210b1a571a5a1756572a372a172a07272a032703120b3a7b0a771a5a172a07272a07120
private theorem box30328_30_gram804_checked : box30328_30_gram804.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram803_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram804_run (by decide +kernel)

private def box30328_30_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram803_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a37263726052653272a05310321063b853b7a2b565723172a072b27186a0b3a072a032a071a5a672a372a172a0726072b052a8b072a0a12071203120b3a7b2a7b0a7b2a672a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_30_gram805_run0 : Option (Grid 12) := box30328_30_gram805_run0Rows.map Grid.ofRows
private theorem box30328_30_gram805_run0_eq : (box30328_30_gram803_right.bind (run row30328Orientation.signs 32 0x763063b8b3a560738653a37263726052653272a05310321063b853b7a2b565723172a072b27186a0b3a072a032a071a5a672a372a172a0726072b052a8b072a0a12071203120b3a7b2a7b0a7b2a672a6a0738073a672a07232707230)) = box30328_30_gram805_run0 := by decide +kernel

private def box30328_30_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram805_run0.bind (run row30328Orientation.signs 14 0x763063b8b3a560738653a37263726052653272a05310321063b853b7))).map Grid.toRows)
private def box30328_30_gram805_run32 : Option (Grid 12) := box30328_30_gram805_run32Rows.map Grid.ofRows
private theorem box30328_30_gram805_run32_eq : (box30328_30_gram805_run0.bind (run row30328Orientation.signs 14 0x763063b8b3a560738653a37263726052653272a05310321063b853b7)) = box30328_30_gram805_run32 := by decide +kernel

private theorem box30328_30_gram805_run : box30328_30_gram803_right.bind (run row30328Orientation.signs 46 0x763063b8b3a560738653a37263726052653272a05310321063b853b7a2b565723172a072b27186a0b3a072a032a071a5a672a372a172a0726072b052a8b072a0a12071203120b3a7b2a7b0a7b2a672a6a0738073a672a07232707230) = box30328_30_gram805_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x763063b8b3a560738653a37263726052653272a05310321063b853b7a2b565723172a072b27186a0b3a072a032a071a5a672a372a172a0726072b052a8b072a0a12071203120b3a7b2a7b0a7b2a672a6a0738073a672a07232707230 box30328_30_gram805_run0_eq (box30328_30_gram805_run32_eq)

def box30328_30_gram805 : Tree 12 := .close 46 0x763063b8b3a560738653a37263726052653272a05310321063b853b7a2b565723172a072b27186a0b3a072a032a071a5a672a372a172a0726072b052a8b072a0a12071203120b3a7b2a7b0a7b2a672a6a0738073a672a07232707230
private theorem box30328_30_gram805_checked : box30328_30_gram805.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram803_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram805_run (by decide +kernel)

def box30328_30_gram803 : Tree 12 := .split 4 0x72a0a0b5b0522150 0 7 (130922616308685) box30328_30_gram804 box30328_30_gram805
private theorem box30328_30_gram803_checked : box30328_30_gram803.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram799_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram803_run box30328_30_gram803_left_eq box30328_30_gram803_right_eq box30328_30_gram804_checked box30328_30_gram805_checked

def box30328_30_gram799 : Tree 12 := .split 5 0xa8b765a7b2a687b5ba75 0 5 (130922616308685) box30328_30_gram800 box30328_30_gram803
private theorem box30328_30_gram799_checked : box30328_30_gram799.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram787_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram799_run box30328_30_gram799_left_eq box30328_30_gram799_right_eq box30328_30_gram800_checked box30328_30_gram803_checked

def box30328_30_gram787 : Tree 12 := .split 2 0x63723270 5 7 (-150019060492472) box30328_30_gram788 box30328_30_gram799
private theorem box30328_30_gram787_checked : box30328_30_gram787.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram786_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram787_run box30328_30_gram787_left_eq box30328_30_gram787_right_eq box30328_30_gram788_checked box30328_30_gram799_checked

private def box30328_30_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram786_right.bind (run row30328Orientation.signs 13 0xa372a0726052532060a2a6726572327072a6a0738073a6727230))).map Grid.toRows)
private def box30328_30_gram806_run0 : Option (Grid 12) := box30328_30_gram806_run0Rows.map Grid.ofRows
private theorem box30328_30_gram806_run0_eq : (box30328_30_gram786_right.bind (run row30328Orientation.signs 13 0xa372a0726052532060a2a6726572327072a6a0738073a6727230)) = box30328_30_gram806_run0 := by decide +kernel

private theorem box30328_30_gram806_run : box30328_30_gram786_right.bind (run row30328Orientation.signs 13 0xa372a0726052532060a2a6726572327072a6a0738073a6727230) = box30328_30_gram806_run0 :=
  box30328_30_gram806_run0_eq

private def box30328_30_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram806_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram806_left : Option (Grid 12) := box30328_30_gram806_leftRows.map Grid.ofRows
private theorem box30328_30_gram806_left_eq : splitChild? row30328Orientation.signs box30328_30_gram806_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram806_left := by decide +kernel

private def box30328_30_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram806_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram806_right : Option (Grid 12) := box30328_30_gram806_rightRows.map Grid.ofRows
private theorem box30328_30_gram806_right_eq : splitChild? row30328Orientation.signs box30328_30_gram806_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram806_right := by decide +kernel

private def box30328_30_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram806_left.bind (run row30328Orientation.signs 21 0x60b880b68073b05287b086a0b2a0a85080b6a0b58073b052605287b08650a8b7b2a7b2a6b0a5ba756572))).map Grid.toRows)
private def box30328_30_gram807_run0 : Option (Grid 12) := box30328_30_gram807_run0Rows.map Grid.ofRows
private theorem box30328_30_gram807_run0_eq : (box30328_30_gram806_left.bind (run row30328Orientation.signs 21 0x60b880b68073b05287b086a0b2a0a85080b6a0b58073b052605287b08650a8b7b2a7b2a6b0a5ba756572)) = box30328_30_gram807_run0 := by decide +kernel

private theorem box30328_30_gram807_run : box30328_30_gram806_left.bind (run row30328Orientation.signs 21 0x60b880b68073b05287b086a0b2a0a85080b6a0b58073b052605287b08650a8b7b2a7b2a6b0a5ba756572) = box30328_30_gram807_run0 :=
  box30328_30_gram807_run0_eq

def box30328_30_gram807 : Tree 12 := .close 21 0x60b880b68073b05287b086a0b2a0a85080b6a0b58073b052605287b08650a8b7b2a7b2a6b0a5ba756572
private theorem box30328_30_gram807_checked : box30328_30_gram807.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram806_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram807_run (by decide +kernel)

private def box30328_30_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram806_right.bind (run row30328Orientation.signs 26 0x763063b860738653b3a063a063b8a3b753b786a0b3a0a83080b6a0b58073b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75))).map Grid.toRows)
private def box30328_30_gram808_run0 : Option (Grid 12) := box30328_30_gram808_run0Rows.map Grid.ofRows
private theorem box30328_30_gram808_run0_eq : (box30328_30_gram806_right.bind (run row30328Orientation.signs 26 0x763063b860738653b3a063a063b8a3b753b786a0b3a0a83080b6a0b58073b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75)) = box30328_30_gram808_run0 := by decide +kernel

private theorem box30328_30_gram808_run : box30328_30_gram806_right.bind (run row30328Orientation.signs 26 0x763063b860738653b3a063a063b8a3b753b786a0b3a0a83080b6a0b58073b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75) = box30328_30_gram808_run0 :=
  box30328_30_gram808_run0_eq

def box30328_30_gram808 : Tree 12 := .close 26 0x763063b860738653b3a063a063b8a3b753b786a0b3a0a83080b6a0b58073b052a8b0865065a7b3a7b2a7b0a7b2a687b5b0a5ba75
private theorem box30328_30_gram808_checked : box30328_30_gram808.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram806_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram808_run (by decide +kernel)

def box30328_30_gram806 : Tree 12 := .split 13 0xa372a0726052532060a2a6726572327072a6a0738073a6727230 5 7 (-150019060492472) box30328_30_gram807 box30328_30_gram808
private theorem box30328_30_gram806_checked : box30328_30_gram806.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram786_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram806_run box30328_30_gram806_left_eq box30328_30_gram806_right_eq box30328_30_gram807_checked box30328_30_gram808_checked

def box30328_30_gram786 : Tree 12 := .split 0 0x0 0 7 (142149976792583) box30328_30_gram787 box30328_30_gram806
theorem box30328_30_gram786_checked : box30328_30_gram786.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram785_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram786_run box30328_30_gram786_left_eq box30328_30_gram786_right_eq box30328_30_gram787_checked box30328_30_gram806_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
