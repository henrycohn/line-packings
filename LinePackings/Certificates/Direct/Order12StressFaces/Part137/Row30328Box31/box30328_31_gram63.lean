module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram47_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram63_run0 : Option (Grid 12) := box30328_31_gram63_run0Rows.map Grid.ofRows
private theorem box30328_31_gram63_run0_eq : (box30328_31_gram47_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram63_run0 := by decide +kernel

private theorem box30328_31_gram63_run : box30328_31_gram47_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram63_run0 :=
  box30328_31_gram63_run0_eq

private def box30328_31_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram63_run0 0 0 0 5 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram63_left : Option (Grid 12) := box30328_31_gram63_leftRows.map Grid.ofRows
private theorem box30328_31_gram63_left_eq : splitChild? row30328Orientation.signs box30328_31_gram63_run0 0 0 0 5 (86448839603442) false = box30328_31_gram63_left := by decide +kernel

private def box30328_31_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram63_run0 0 0 0 5 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram63_right : Option (Grid 12) := box30328_31_gram63_rightRows.map Grid.ofRows
private theorem box30328_31_gram63_right_eq : splitChild? row30328Orientation.signs box30328_31_gram63_run0 0 0 0 5 (86448839603442) true = box30328_31_gram63_right := by decide +kernel

private def box30328_31_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram63_left.bind (run row30328Orientation.signs 1 0xa051))).map Grid.toRows)
private def box30328_31_gram64_run0 : Option (Grid 12) := box30328_31_gram64_run0Rows.map Grid.ofRows
private theorem box30328_31_gram64_run0_eq : (box30328_31_gram63_left.bind (run row30328Orientation.signs 1 0xa051)) = box30328_31_gram64_run0 := by decide +kernel

private theorem box30328_31_gram64_run : box30328_31_gram63_left.bind (run row30328Orientation.signs 1 0xa051) = box30328_31_gram64_run0 :=
  box30328_31_gram64_run0_eq

private def box30328_31_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram64_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram64_left : Option (Grid 12) := box30328_31_gram64_leftRows.map Grid.ofRows
private theorem box30328_31_gram64_left_eq : splitChild? row30328Orientation.signs box30328_31_gram64_run0 0 0 0 7 (108857933793623) false = box30328_31_gram64_left := by decide +kernel

private def box30328_31_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram64_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram64_right : Option (Grid 12) := box30328_31_gram64_rightRows.map Grid.ofRows
private theorem box30328_31_gram64_right_eq : splitChild? row30328Orientation.signs box30328_31_gram64_run0 0 0 0 7 (108857933793623) true = box30328_31_gram64_right := by decide +kernel

private def box30328_31_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram64_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210))).map Grid.toRows)
private def box30328_31_gram65_run0 : Option (Grid 12) := box30328_31_gram65_run0Rows.map Grid.ofRows
private theorem box30328_31_gram65_run0_eq : (box30328_31_gram64_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210)) = box30328_31_gram65_run0 := by decide +kernel

private theorem box30328_31_gram65_run : box30328_31_gram64_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727210) = box30328_31_gram65_run0 :=
  box30328_31_gram65_run0_eq

def box30328_31_gram65 : Tree 12 := .close 4 0x70a5a075a0727210
private theorem box30328_31_gram65_checked : box30328_31_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram65_run (by decide +kernel)

private def box30328_31_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram64_right.bind (run row30328Orientation.signs 10 0xb750b0a5a075b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_31_gram66_run0 : Option (Grid 12) := box30328_31_gram66_run0Rows.map Grid.ofRows
private theorem box30328_31_gram66_run0_eq : (box30328_31_gram64_right.bind (run row30328Orientation.signs 10 0xb750b0a5a075b073b3a2a372a072327072507230)) = box30328_31_gram66_run0 := by decide +kernel

private theorem box30328_31_gram66_run : box30328_31_gram64_right.bind (run row30328Orientation.signs 10 0xb750b0a5a075b073b3a2a372a072327072507230) = box30328_31_gram66_run0 :=
  box30328_31_gram66_run0_eq

def box30328_31_gram66 : Tree 12 := .close 10 0xb750b0a5a075b073b3a2a372a072327072507230
private theorem box30328_31_gram66_checked : box30328_31_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram66_run (by decide +kernel)

def box30328_31_gram64 : Tree 12 := .split 1 0xa051 0 7 (108857933793623) box30328_31_gram65 box30328_31_gram66
private theorem box30328_31_gram64_checked : box30328_31_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram63_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram64_run box30328_31_gram64_left_eq box30328_31_gram64_right_eq box30328_31_gram65_checked box30328_31_gram66_checked

private def box30328_31_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram63_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_31_gram67_run0 : Option (Grid 12) := box30328_31_gram67_run0Rows.map Grid.ofRows
private theorem box30328_31_gram67_run0_eq : (box30328_31_gram63_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_31_gram67_run0 := by decide +kernel

private theorem box30328_31_gram67_run : box30328_31_gram63_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_31_gram67_run0 :=
  box30328_31_gram67_run0_eq

private def box30328_31_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram67_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram67_left : Option (Grid 12) := box30328_31_gram67_leftRows.map Grid.ofRows
private theorem box30328_31_gram67_left_eq : splitChild? row30328Orientation.signs box30328_31_gram67_run0 0 0 0 7 (108857933793623) false = box30328_31_gram67_left := by decide +kernel

private def box30328_31_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram67_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram67_right : Option (Grid 12) := box30328_31_gram67_rightRows.map Grid.ofRows
private theorem box30328_31_gram67_right_eq : splitChild? row30328Orientation.signs box30328_31_gram67_run0 0 0 0 7 (108857933793623) true = box30328_31_gram67_right := by decide +kernel

private def box30328_31_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram67_left.bind (run row30328Orientation.signs 27 0x70a5a075a05353b7b3a0a372a072b052b271b071a05132705320721071a5a175b073b3a2a372a17232707120721071a5a17271207210))).map Grid.toRows)
private def box30328_31_gram68_run0 : Option (Grid 12) := box30328_31_gram68_run0Rows.map Grid.ofRows
private theorem box30328_31_gram68_run0_eq : (box30328_31_gram67_left.bind (run row30328Orientation.signs 27 0x70a5a075a05353b7b3a0a372a072b052b271b071a05132705320721071a5a175b073b3a2a372a17232707120721071a5a17271207210)) = box30328_31_gram68_run0 := by decide +kernel

private theorem box30328_31_gram68_run : box30328_31_gram67_left.bind (run row30328Orientation.signs 27 0x70a5a075a05353b7b3a0a372a072b052b271b071a05132705320721071a5a175b073b3a2a372a17232707120721071a5a17271207210) = box30328_31_gram68_run0 :=
  box30328_31_gram68_run0_eq

def box30328_31_gram68 : Tree 12 := .close 27 0x70a5a075a05353b7b3a0a372a072b052b271b071a05132705320721071a5a175b073b3a2a372a17232707120721071a5a17271207210
private theorem box30328_31_gram68_checked : box30328_31_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram67_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram68_run (by decide +kernel)

private def box30328_31_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram67_right.bind (run row30328Orientation.signs 32 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120b210721071a5b073a372a072a051b3a03270a120721071a5b073a372a072a12071207210b3a771a5a372a072a05172a0a120a0738073a0723270725072307120))).map Grid.toRows)
private def box30328_31_gram69_run0 : Option (Grid 12) := box30328_31_gram69_run0Rows.map Grid.ofRows
private theorem box30328_31_gram69_run0_eq : (box30328_31_gram67_right.bind (run row30328Orientation.signs 32 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120b210721071a5b073a372a072a051b3a03270a120721071a5b073a372a072a12071207210b3a771a5a372a072a05172a0a120a0738073a0723270725072307120)) = box30328_31_gram69_run0 := by decide +kernel

private def box30328_31_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram69_run0.bind (run row30328Orientation.signs 32 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120))).map Grid.toRows)
private def box30328_31_gram69_run32 : Option (Grid 12) := box30328_31_gram69_run32Rows.map Grid.ofRows
private theorem box30328_31_gram69_run32_eq : (box30328_31_gram69_run0.bind (run row30328Orientation.signs 32 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120)) = box30328_31_gram69_run32 := by decide +kernel

private def box30328_31_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram69_run32.bind (run row30328Orientation.signs 11 0x60756573765370536372607260527632653253705310))).map Grid.toRows)
private def box30328_31_gram69_run64 : Option (Grid 12) := box30328_31_gram69_run64Rows.map Grid.ofRows
private theorem box30328_31_gram69_run64_eq : (box30328_31_gram69_run32.bind (run row30328Orientation.signs 11 0x60756573765370536372607260527632653253705310)) = box30328_31_gram69_run64 := by decide +kernel

private theorem box30328_31_gram69_run : box30328_31_gram67_right.bind (run row30328Orientation.signs 75 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120b210721071a5b073a372a072a051b3a03270a120721071a5b073a372a072a12071207210b3a771a5a372a072a05172a0a120a0738073a0723270725072307120) = box30328_31_gram69_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120b210721071a5b073a372a072a051b3a03270a120721071a5b073a372a072a12071207210b3a771a5a372a072a05172a0a120a0738073a0723270725072307120 box30328_31_gram69_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120 box30328_31_gram69_run32_eq (box30328_31_gram69_run64_eq))

def box30328_31_gram69 : Tree 12 := .close 75 0x60756573765370536372607260527632653253705310321063b853b7b3a5a37286b08650315053207210321053b731b7b07380536572605265b0b3a05320321053b731b7b073a372a0726072b052b3a0327071203120b210721071a5b073a372a072a051b3a03270a120721071a5b073a372a072a12071207210b3a771a5a372a072a05172a0a120a0738073a0723270725072307120
private theorem box30328_31_gram69_checked : box30328_31_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram67_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram69_run (by decide +kernel)

def box30328_31_gram67 : Tree 12 := .split 2 0xb0522150 0 7 (108857933793623) box30328_31_gram68 box30328_31_gram69
private theorem box30328_31_gram67_checked : box30328_31_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram63_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram67_run box30328_31_gram67_left_eq box30328_31_gram67_right_eq box30328_31_gram68_checked box30328_31_gram69_checked

def box30328_31_gram63 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (86448839603442) box30328_31_gram64 box30328_31_gram67
theorem box30328_31_gram63_checked : box30328_31_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram63_run box30328_31_gram63_left_eq box30328_31_gram63_right_eq box30328_31_gram64_checked box30328_31_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
