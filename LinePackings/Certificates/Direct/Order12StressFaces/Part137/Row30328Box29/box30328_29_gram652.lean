module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram651_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_29_gram652_run0 : Option (Grid 12) := box30328_29_gram652_run0Rows.map Grid.ofRows
private theorem box30328_29_gram652_run0_eq : (box30328_29_gram651_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_29_gram652_run0 := by decide +kernel

private theorem box30328_29_gram652_run : box30328_29_gram651_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_29_gram652_run0 :=
  box30328_29_gram652_run0_eq

private def box30328_29_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram652_run0 0 0 0 7 (74327698933506) false).map Grid.toRows)
private def box30328_29_gram652_left : Option (Grid 12) := box30328_29_gram652_leftRows.map Grid.ofRows
private theorem box30328_29_gram652_left_eq : splitChild? row30328Orientation.signs box30328_29_gram652_run0 0 0 0 7 (74327698933506) false = box30328_29_gram652_left := by decide +kernel

private def box30328_29_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram652_run0 0 0 0 7 (74327698933506) true).map Grid.toRows)
private def box30328_29_gram652_right : Option (Grid 12) := box30328_29_gram652_rightRows.map Grid.ofRows
private theorem box30328_29_gram652_right_eq : splitChild? row30328Orientation.signs box30328_29_gram652_run0 0 0 0 7 (74327698933506) true = box30328_29_gram652_right := by decide +kernel

private def box30328_29_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram652_left.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_29_gram653_run0 : Option (Grid 12) := box30328_29_gram653_run0Rows.map Grid.ofRows
private theorem box30328_29_gram653_run0_eq : (box30328_29_gram652_left.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_29_gram653_run0 := by decide +kernel

private theorem box30328_29_gram653_run : box30328_29_gram652_left.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_29_gram653_run0 :=
  box30328_29_gram653_run0_eq

def box30328_29_gram653 : Tree 12 := .close 3 0x607560526570
private theorem box30328_29_gram653_checked : box30328_29_gram653.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram652_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram653_run (by decide +kernel)

private def box30328_29_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram652_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_29_gram654_run0 : Option (Grid 12) := box30328_29_gram654_run0Rows.map Grid.ofRows
private theorem box30328_29_gram654_run0_eq : (box30328_29_gram652_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_29_gram654_run0 := by decide +kernel

private theorem box30328_29_gram654_run : box30328_29_gram652_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_29_gram654_run0 :=
  box30328_29_gram654_run0_eq

private def box30328_29_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram654_run0 0 0 5 7 (-92350290901830) false).map Grid.toRows)
private def box30328_29_gram654_left : Option (Grid 12) := box30328_29_gram654_leftRows.map Grid.ofRows
private theorem box30328_29_gram654_left_eq : splitChild? row30328Orientation.signs box30328_29_gram654_run0 0 0 5 7 (-92350290901830) false = box30328_29_gram654_left := by decide +kernel

private def box30328_29_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram654_run0 0 0 5 7 (-92350290901830) true).map Grid.toRows)
private def box30328_29_gram654_right : Option (Grid 12) := box30328_29_gram654_rightRows.map Grid.ofRows
private theorem box30328_29_gram654_right_eq : splitChild? row30328Orientation.signs box30328_29_gram654_run0 0 0 5 7 (-92350290901830) true = box30328_29_gram654_right := by decide +kernel

private def box30328_29_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram654_left.bind (run row30328Orientation.signs 9 0xa07272b58765b05265b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_29_gram655_run0 : Option (Grid 12) := box30328_29_gram655_run0Rows.map Grid.ofRows
private theorem box30328_29_gram655_run0_eq : (box30328_29_gram654_left.bind (run row30328Orientation.signs 9 0xa07272b58765b05265b7b2a672a6a6b5ba75)) = box30328_29_gram655_run0 := by decide +kernel

private theorem box30328_29_gram655_run : box30328_29_gram654_left.bind (run row30328Orientation.signs 9 0xa07272b58765b05265b7b2a672a6a6b5ba75) = box30328_29_gram655_run0 :=
  box30328_29_gram655_run0_eq

private def box30328_29_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram655_run0 0 0 0 7 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram655_left : Option (Grid 12) := box30328_29_gram655_leftRows.map Grid.ofRows
private theorem box30328_29_gram655_left_eq : splitChild? row30328Orientation.signs box30328_29_gram655_run0 0 0 0 7 (96827986068339) false = box30328_29_gram655_left := by decide +kernel

private def box30328_29_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram655_run0 0 0 0 7 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram655_right : Option (Grid 12) := box30328_29_gram655_rightRows.map Grid.ofRows
private theorem box30328_29_gram655_right_eq : splitChild? row30328Orientation.signs box30328_29_gram655_run0 0 0 0 7 (96827986068339) true = box30328_29_gram655_right := by decide +kernel

private def box30328_29_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram655_left.bind (run row30328Orientation.signs 13 0x76507620652072b560756572607272a0b2a6a051a6b0a120a0b7))).map Grid.toRows)
private def box30328_29_gram656_run0 : Option (Grid 12) := box30328_29_gram656_run0Rows.map Grid.ofRows
private theorem box30328_29_gram656_run0_eq : (box30328_29_gram655_left.bind (run row30328Orientation.signs 13 0x76507620652072b560756572607272a0b2a6a051a6b0a120a0b7)) = box30328_29_gram656_run0 := by decide +kernel

private theorem box30328_29_gram656_run : box30328_29_gram655_left.bind (run row30328Orientation.signs 13 0x76507620652072b560756572607272a0b2a6a051a6b0a120a0b7) = box30328_29_gram656_run0 :=
  box30328_29_gram656_run0_eq

def box30328_29_gram656 : Tree 12 := .close 13 0x76507620652072b560756572607272a0b2a6a051a6b0a120a0b7
private theorem box30328_29_gram656_checked : box30328_29_gram656.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram655_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram656_run (by decide +kernel)

private def box30328_29_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram655_right.bind (run row30328Orientation.signs 10 0xb2a6a6b0a0b7b052b2a6a6b0a0b7b0a7a0738073))).map Grid.toRows)
private def box30328_29_gram657_run0 : Option (Grid 12) := box30328_29_gram657_run0Rows.map Grid.ofRows
private theorem box30328_29_gram657_run0_eq : (box30328_29_gram655_right.bind (run row30328Orientation.signs 10 0xb2a6a6b0a0b7b052b2a6a6b0a0b7b0a7a0738073)) = box30328_29_gram657_run0 := by decide +kernel

private theorem box30328_29_gram657_run : box30328_29_gram655_right.bind (run row30328Orientation.signs 10 0xb2a6a6b0a0b7b052b2a6a6b0a0b7b0a7a0738073) = box30328_29_gram657_run0 :=
  box30328_29_gram657_run0_eq

private def box30328_29_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram657_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram657_left : Option (Grid 12) := box30328_29_gram657_leftRows.map Grid.ofRows
private theorem box30328_29_gram657_left_eq : splitChild? row30328Orientation.signs box30328_29_gram657_run0 0 0 0 5 (141828560338006) false = box30328_29_gram657_left := by decide +kernel

private def box30328_29_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram657_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram657_right : Option (Grid 12) := box30328_29_gram657_rightRows.map Grid.ofRows
private theorem box30328_29_gram657_right_eq : splitChild? row30328Orientation.signs box30328_29_gram657_run0 0 0 0 5 (141828560338006) true = box30328_29_gram657_right := by decide +kernel

private def box30328_29_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram657_left.bind (run row30328Orientation.signs 15 0xba50a0b750b7b0a7a0b5b0a5ba70a0b7b0a7b0a5a051a120a0b7b0522150))).map Grid.toRows)
private def box30328_29_gram658_run0 : Option (Grid 12) := box30328_29_gram658_run0Rows.map Grid.ofRows
private theorem box30328_29_gram658_run0_eq : (box30328_29_gram657_left.bind (run row30328Orientation.signs 15 0xba50a0b750b7b0a7a0b5b0a5ba70a0b7b0a7b0a5a051a120a0b7b0522150)) = box30328_29_gram658_run0 := by decide +kernel

private theorem box30328_29_gram658_run : box30328_29_gram657_left.bind (run row30328Orientation.signs 15 0xba50a0b750b7b0a7a0b5b0a5ba70a0b7b0a7b0a5a051a120a0b7b0522150) = box30328_29_gram658_run0 :=
  box30328_29_gram658_run0_eq

def box30328_29_gram658 : Tree 12 := .close 15 0xba50a0b750b7b0a7a0b5b0a5ba70a0b7b0a7b0a5a051a120a0b7b0522150
private theorem box30328_29_gram658_checked : box30328_29_gram658.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram657_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram658_run (by decide +kernel)

private def box30328_29_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram657_right.bind (run row30328Orientation.signs 5 0xb052b2a6a6b060522150))).map Grid.toRows)
private def box30328_29_gram659_run0 : Option (Grid 12) := box30328_29_gram659_run0Rows.map Grid.ofRows
private theorem box30328_29_gram659_run0_eq : (box30328_29_gram657_right.bind (run row30328Orientation.signs 5 0xb052b2a6a6b060522150)) = box30328_29_gram659_run0 := by decide +kernel

private theorem box30328_29_gram659_run : box30328_29_gram657_right.bind (run row30328Orientation.signs 5 0xb052b2a6a6b060522150) = box30328_29_gram659_run0 :=
  box30328_29_gram659_run0_eq

private def box30328_29_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram659_run0 0 0 5 7 (-110898186303675) false).map Grid.toRows)
private def box30328_29_gram659_left : Option (Grid 12) := box30328_29_gram659_leftRows.map Grid.ofRows
private theorem box30328_29_gram659_left_eq : splitChild? row30328Orientation.signs box30328_29_gram659_run0 0 0 5 7 (-110898186303675) false = box30328_29_gram659_left := by decide +kernel

private def box30328_29_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram659_run0 0 0 5 7 (-110898186303675) true).map Grid.toRows)
private def box30328_29_gram659_right : Option (Grid 12) := box30328_29_gram659_rightRows.map Grid.ofRows
private theorem box30328_29_gram659_right_eq : splitChild? row30328Orientation.signs box30328_29_gram659_run0 0 0 5 7 (-110898186303675) true = box30328_29_gram659_right := by decide +kernel

private def box30328_29_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram659_left.bind (run row30328Orientation.signs 32 0x76507630652063b86587b3878675876560736052873063b86587b3878675876580736572805282a072a063708730a0b7a8b682b6a8758675876580736372b05280526052a051a6b082a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765))).map Grid.toRows)
private def box30328_29_gram660_run0 : Option (Grid 12) := box30328_29_gram660_run0Rows.map Grid.ofRows
private theorem box30328_29_gram660_run0_eq : (box30328_29_gram659_left.bind (run row30328Orientation.signs 32 0x76507630652063b86587b3878675876560736052873063b86587b3878675876580736572805282a072a063708730a0b7a8b682b6a8758675876580736372b05280526052a051a6b082a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765)) = box30328_29_gram660_run0 := by decide +kernel

private def box30328_29_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram660_run0.bind (run row30328Orientation.signs 19 0x76507630652063b86587b3878675876560736052873063b86587b38786758765807365728052))).map Grid.toRows)
private def box30328_29_gram660_run32 : Option (Grid 12) := box30328_29_gram660_run32Rows.map Grid.ofRows
private theorem box30328_29_gram660_run32_eq : (box30328_29_gram660_run0.bind (run row30328Orientation.signs 19 0x76507630652063b86587b3878675876560736052873063b86587b38786758765807365728052)) = box30328_29_gram660_run32 := by decide +kernel

private theorem box30328_29_gram660_run : box30328_29_gram659_left.bind (run row30328Orientation.signs 51 0x76507630652063b86587b3878675876560736052873063b86587b3878675876580736572805282a072a063708730a0b7a8b682b6a8758675876580736372b05280526052a051a6b082a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765) = box30328_29_gram660_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x76507630652063b86587b3878675876560736052873063b86587b3878675876580736572805282a072a063708730a0b7a8b682b6a8758675876580736372b05280526052a051a6b082a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765 box30328_29_gram660_run0_eq (box30328_29_gram660_run32_eq)

def box30328_29_gram660 : Tree 12 := .close 51 0x76507630652063b86587b3878675876560736052873063b86587b3878675876580736572805282a072a063708730a0b7a8b682b6a8758675876580736372b05280526052a051a6b082a03270a120a8b765b7a0b7b3a782b6b2a6a8b5a2b572b5ba7586758765
private theorem box30328_29_gram660_checked : box30328_29_gram660.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram659_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram660_run (by decide +kernel)

private def box30328_29_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram659_right.bind (run row30328Orientation.signs 7 0xb6526570765065b765a7b2a6ba75))).map Grid.toRows)
private def box30328_29_gram661_run0 : Option (Grid 12) := box30328_29_gram661_run0Rows.map Grid.ofRows
private theorem box30328_29_gram661_run0_eq : (box30328_29_gram659_right.bind (run row30328Orientation.signs 7 0xb6526570765065b765a7b2a6ba75)) = box30328_29_gram661_run0 := by decide +kernel

private theorem box30328_29_gram661_run : box30328_29_gram659_right.bind (run row30328Orientation.signs 7 0xb6526570765065b765a7b2a6ba75) = box30328_29_gram661_run0 :=
  box30328_29_gram661_run0_eq

def box30328_29_gram661 : Tree 12 := .close 7 0xb6526570765065b765a7b2a6ba75
private theorem box30328_29_gram661_checked : box30328_29_gram661.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram659_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram661_run (by decide +kernel)

def box30328_29_gram659 : Tree 12 := .split 5 0xb052b2a6a6b060522150 5 7 (-110898186303675) box30328_29_gram660 box30328_29_gram661
private theorem box30328_29_gram659_checked : box30328_29_gram659.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram657_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram659_run box30328_29_gram659_left_eq box30328_29_gram659_right_eq box30328_29_gram660_checked box30328_29_gram661_checked

def box30328_29_gram657 : Tree 12 := .split 10 0xb2a6a6b0a0b7b052b2a6a6b0a0b7b0a7a0738073 0 5 (141828560338006) box30328_29_gram658 box30328_29_gram659
private theorem box30328_29_gram657_checked : box30328_29_gram657.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram655_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram657_run box30328_29_gram657_left_eq box30328_29_gram657_right_eq box30328_29_gram658_checked box30328_29_gram659_checked

def box30328_29_gram655 : Tree 12 := .split 9 0xa07272b58765b05265b7b2a672a6a6b5ba75 0 7 (96827986068339) box30328_29_gram656 box30328_29_gram657
private theorem box30328_29_gram655_checked : box30328_29_gram655.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram654_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram655_run box30328_29_gram655_left_eq box30328_29_gram655_right_eq box30328_29_gram656_checked box30328_29_gram657_checked

private def box30328_29_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram654_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_29_gram662_run0 : Option (Grid 12) := box30328_29_gram662_run0Rows.map Grid.ofRows
private theorem box30328_29_gram662_run0_eq : (box30328_29_gram654_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_29_gram662_run0 := by decide +kernel

private theorem box30328_29_gram662_run : box30328_29_gram654_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_29_gram662_run0 :=
  box30328_29_gram662_run0_eq

def box30328_29_gram662 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_29_gram662_checked : box30328_29_gram662.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram654_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram662_run (by decide +kernel)

def box30328_29_gram654 : Tree 12 := .split 1 0xa073 5 7 (-92350290901830) box30328_29_gram655 box30328_29_gram662
private theorem box30328_29_gram654_checked : box30328_29_gram654.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram652_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram654_run box30328_29_gram654_left_eq box30328_29_gram654_right_eq box30328_29_gram655_checked box30328_29_gram662_checked

def box30328_29_gram652 : Tree 12 := .split 2 0x60522150 0 7 (74327698933506) box30328_29_gram653 box30328_29_gram654
theorem box30328_29_gram652_checked : box30328_29_gram652.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram651_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram652_run box30328_29_gram652_left_eq box30328_29_gram652_right_eq box30328_29_gram653_checked box30328_29_gram654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
