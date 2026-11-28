module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_12_gram591_run : box36647_12_gram483_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram483_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram483_right

private def box36647_12_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram483_right 0 0 5 6 (174951694146125) false).map Grid.toRows)
private def box36647_12_gram591_left : Option (Grid 11) := box36647_12_gram591_leftRows.map Grid.ofRows
private theorem box36647_12_gram591_left_eq : splitChild? row36647Orientation.signs box36647_12_gram483_right 0 0 5 6 (174951694146125) false = box36647_12_gram591_left := by decide +kernel

private def box36647_12_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram483_right 0 0 5 6 (174951694146125) true).map Grid.toRows)
private def box36647_12_gram591_right : Option (Grid 11) := box36647_12_gram591_rightRows.map Grid.ofRows
private theorem box36647_12_gram591_right_eq : splitChild? row36647Orientation.signs box36647_12_gram483_right 0 0 5 6 (174951694146125) true = box36647_12_gram591_right := by decide +kernel

private def box36647_12_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram591_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_12_gram592_run0 : Option (Grid 11) := box36647_12_gram592_run0Rows.map Grid.ofRows
private theorem box36647_12_gram592_run0_eq : (box36647_12_gram591_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_12_gram592_run0 := by decide +kernel

private theorem box36647_12_gram592_run : box36647_12_gram591_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_12_gram592_run0 :=
  box36647_12_gram592_run0_eq

private def box36647_12_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram592_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
private def box36647_12_gram592_left : Option (Grid 11) := box36647_12_gram592_leftRows.map Grid.ofRows
private theorem box36647_12_gram592_left_eq : splitChild? row36647Orientation.signs box36647_12_gram592_run0 0 0 4 5 (25825980293135) false = box36647_12_gram592_left := by decide +kernel

private def box36647_12_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram592_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
private def box36647_12_gram592_right : Option (Grid 11) := box36647_12_gram592_rightRows.map Grid.ofRows
private theorem box36647_12_gram592_right_eq : splitChild? row36647Orientation.signs box36647_12_gram592_run0 0 0 4 5 (25825980293135) true = box36647_12_gram592_right := by decide +kernel

private def box36647_12_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram592_left.bind (run row36647Orientation.signs 4 0x2154426542514051))).map Grid.toRows)
private def box36647_12_gram593_run0 : Option (Grid 11) := box36647_12_gram593_run0Rows.map Grid.ofRows
private theorem box36647_12_gram593_run0_eq : (box36647_12_gram592_left.bind (run row36647Orientation.signs 4 0x2154426542514051)) = box36647_12_gram593_run0 := by decide +kernel

private theorem box36647_12_gram593_run : box36647_12_gram592_left.bind (run row36647Orientation.signs 4 0x2154426542514051) = box36647_12_gram593_run0 :=
  box36647_12_gram593_run0_eq

private def box36647_12_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram593_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram593_left : Option (Grid 11) := box36647_12_gram593_leftRows.map Grid.ofRows
private theorem box36647_12_gram593_left_eq : splitChild? row36647Orientation.signs box36647_12_gram593_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram593_left := by decide +kernel

private def box36647_12_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram593_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram593_right : Option (Grid 11) := box36647_12_gram593_rightRows.map Grid.ofRows
private theorem box36647_12_gram593_right_eq : splitChild? row36647Orientation.signs box36647_12_gram593_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram593_right := by decide +kernel

private theorem box36647_12_gram594_run : box36647_12_gram593_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram593_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram593_left

private def box36647_12_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram593_left 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram594_left : Option (Grid 11) := box36647_12_gram594_leftRows.map Grid.ofRows
private theorem box36647_12_gram594_left_eq : splitChild? row36647Orientation.signs box36647_12_gram593_left 0 0 4 5 (13398837472052) false = box36647_12_gram594_left := by decide +kernel

private def box36647_12_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram593_left 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram594_right : Option (Grid 11) := box36647_12_gram594_rightRows.map Grid.ofRows
private theorem box36647_12_gram594_right_eq : splitChild? row36647Orientation.signs box36647_12_gram593_left 0 0 4 5 (13398837472052) true = box36647_12_gram594_right := by decide +kernel

private def box36647_12_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram594_left.bind (run row36647Orientation.signs 8 0x615242104052421042656194915421545062605240525041))).map Grid.toRows)
private def box36647_12_gram595_run0 : Option (Grid 11) := box36647_12_gram595_run0Rows.map Grid.ofRows
private theorem box36647_12_gram595_run0_eq : (box36647_12_gram594_left.bind (run row36647Orientation.signs 8 0x615242104052421042656194915421545062605240525041)) = box36647_12_gram595_run0 := by decide +kernel

private def box36647_12_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram595_run0.bind (run row36647Orientation.signs 4 0x6152421040524210))).map Grid.toRows)
private def box36647_12_gram595_run8 : Option (Grid 11) := box36647_12_gram595_run8Rows.map Grid.ofRows
private theorem box36647_12_gram595_run8_eq : (box36647_12_gram595_run0.bind (run row36647Orientation.signs 4 0x6152421040524210)) = box36647_12_gram595_run8 := by decide +kernel

private theorem box36647_12_gram595_run : box36647_12_gram594_left.bind (run row36647Orientation.signs 12 0x615242104052421042656194915421545062605240525041) = box36647_12_gram595_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x615242104052421042656194915421545062605240525041 box36647_12_gram595_run0_eq (box36647_12_gram595_run8_eq)

private def box36647_12_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram595_run8 0 0 4 6 (-137670265682879) false).map Grid.toRows)
private def box36647_12_gram595_left : Option (Grid 11) := box36647_12_gram595_leftRows.map Grid.ofRows
private theorem box36647_12_gram595_left_eq : splitChild? row36647Orientation.signs box36647_12_gram595_run8 0 0 4 6 (-137670265682879) false = box36647_12_gram595_left := by decide +kernel

private def box36647_12_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram595_run8 0 0 4 6 (-137670265682879) true).map Grid.toRows)
private def box36647_12_gram595_right : Option (Grid 11) := box36647_12_gram595_rightRows.map Grid.ofRows
private theorem box36647_12_gram595_right_eq : splitChild? row36647Orientation.signs box36647_12_gram595_run8 0 0 4 6 (-137670265682879) true = box36647_12_gram595_right := by decide +kernel

private def box36647_12_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram595_left.bind (run row36647Orientation.signs 5 0x9864904186a46194a465))).map Grid.toRows)
private def box36647_12_gram596_run0 : Option (Grid 11) := box36647_12_gram596_run0Rows.map Grid.ofRows
private theorem box36647_12_gram596_run0_eq : (box36647_12_gram595_left.bind (run row36647Orientation.signs 5 0x9864904186a46194a465)) = box36647_12_gram596_run0 := by decide +kernel

private theorem box36647_12_gram596_run : box36647_12_gram595_left.bind (run row36647Orientation.signs 5 0x9864904186a46194a465) = box36647_12_gram596_run0 :=
  box36647_12_gram596_run0_eq

private def box36647_12_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram596_run0 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram596_left : Option (Grid 11) := box36647_12_gram596_leftRows.map Grid.ofRows
private theorem box36647_12_gram596_left_eq : splitChild? row36647Orientation.signs box36647_12_gram596_run0 0 0 5 6 (162524551325042) false = box36647_12_gram596_left := by decide +kernel

private def box36647_12_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram596_run0 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram596_right : Option (Grid 11) := box36647_12_gram596_rightRows.map Grid.ofRows
private theorem box36647_12_gram596_right_eq : splitChild? row36647Orientation.signs box36647_12_gram596_run0 0 0 5 6 (162524551325042) true = box36647_12_gram596_right := by decide +kernel

private def box36647_12_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram596_left.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a964916490546152a0526052504240618096a46542652165956461526052))).map Grid.toRows)
private def box36647_12_gram597_run0 : Option (Grid 11) := box36647_12_gram597_run0Rows.map Grid.ofRows
private theorem box36647_12_gram597_run0_eq : (box36647_12_gram596_left.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a964916490546152a0526052504240618096a46542652165956461526052)) = box36647_12_gram597_run0 := by decide +kernel

private def box36647_12_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram597_run0.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a964916490546152a05260525042))).map Grid.toRows)
private def box36647_12_gram597_run8 : Option (Grid 11) := box36647_12_gram597_run8Rows.map Grid.ofRows
private theorem box36647_12_gram597_run8_eq : (box36647_12_gram597_run0.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a964916490546152a05260525042)) = box36647_12_gram597_run8 := by decide +kernel

private def box36647_12_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram597_run8.bind (run row36647Orientation.signs 6 0x941090a840a88096a06586a4))).map Grid.toRows)
private def box36647_12_gram597_run16 : Option (Grid 11) := box36647_12_gram597_run16Rows.map Grid.ofRows
private theorem box36647_12_gram597_run16_eq : (box36647_12_gram597_run8.bind (run row36647Orientation.signs 6 0x941090a840a88096a06586a4)) = box36647_12_gram597_run16 := by decide +kernel

private theorem box36647_12_gram597_run : box36647_12_gram596_left.bind (run row36647Orientation.signs 22 0x941090a840a88096a06586a4a084a964916490546152a0526052504240618096a46542652165956461526052) = box36647_12_gram597_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x941090a840a88096a06586a4a084a964916490546152a0526052504240618096a46542652165956461526052 box36647_12_gram597_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x941090a840a88096a06586a4a084a964916490546152a05260525042 box36647_12_gram597_run8_eq (box36647_12_gram597_run16_eq))

def box36647_12_gram597 : Tree 11 := .close 22 0x941090a840a88096a06586a4a084a964916490546152a0526052504240618096a46542652165956461526052
private theorem box36647_12_gram597_checked : box36647_12_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram596_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram597_run (by decide +kernel)

private def box36647_12_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram596_right.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a9649054a0526052405250428096a46542659564))).map Grid.toRows)
private def box36647_12_gram598_run0 : Option (Grid 11) := box36647_12_gram598_run0Rows.map Grid.ofRows
private theorem box36647_12_gram598_run0_eq : (box36647_12_gram596_right.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a9649054a0526052405250428096a46542659564)) = box36647_12_gram598_run0 := by decide +kernel

private def box36647_12_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram598_run0.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a9649054))).map Grid.toRows)
private def box36647_12_gram598_run8 : Option (Grid 11) := box36647_12_gram598_run8Rows.map Grid.ofRows
private theorem box36647_12_gram598_run8_eq : (box36647_12_gram598_run0.bind (run row36647Orientation.signs 8 0x914090a840a88096a06586a4a084a9649054)) = box36647_12_gram598_run8 := by decide +kernel

private def box36647_12_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram598_run8.bind (run row36647Orientation.signs 1 0x9140))).map Grid.toRows)
private def box36647_12_gram598_run16 : Option (Grid 11) := box36647_12_gram598_run16Rows.map Grid.ofRows
private theorem box36647_12_gram598_run16_eq : (box36647_12_gram598_run8.bind (run row36647Orientation.signs 1 0x9140)) = box36647_12_gram598_run16 := by decide +kernel

private theorem box36647_12_gram598_run : box36647_12_gram596_right.bind (run row36647Orientation.signs 17 0x914090a840a88096a06586a4a084a9649054a0526052405250428096a46542659564) = box36647_12_gram598_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x914090a840a88096a06586a4a084a9649054a0526052405250428096a46542659564 box36647_12_gram598_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x914090a840a88096a06586a4a084a9649054 box36647_12_gram598_run8_eq (box36647_12_gram598_run16_eq))

def box36647_12_gram598 : Tree 11 := .close 17 0x914090a840a88096a06586a4a084a9649054a0526052405250428096a46542659564
private theorem box36647_12_gram598_checked : box36647_12_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram596_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram598_run (by decide +kernel)

def box36647_12_gram596 : Tree 11 := .split 5 0x9864904186a46194a465 5 6 (162524551325042) box36647_12_gram597 box36647_12_gram598
private theorem box36647_12_gram596_checked : box36647_12_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram595_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram596_run box36647_12_gram596_left_eq box36647_12_gram596_right_eq box36647_12_gram597_checked box36647_12_gram598_checked

private def box36647_12_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram595_right.bind (run row36647Orientation.signs 4 0x6542421042654061))).map Grid.toRows)
private def box36647_12_gram599_run0 : Option (Grid 11) := box36647_12_gram599_run0Rows.map Grid.ofRows
private theorem box36647_12_gram599_run0_eq : (box36647_12_gram595_right.bind (run row36647Orientation.signs 4 0x6542421042654061)) = box36647_12_gram599_run0 := by decide +kernel

private theorem box36647_12_gram599_run : box36647_12_gram595_right.bind (run row36647Orientation.signs 4 0x6542421042654061) = box36647_12_gram599_run0 :=
  box36647_12_gram599_run0_eq

def box36647_12_gram599 : Tree 11 := .close 4 0x6542421042654061
private theorem box36647_12_gram599_checked : box36647_12_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram595_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram599_run (by decide +kernel)

def box36647_12_gram595 : Tree 11 := .split 12 0x615242104052421042656194915421545062605240525041 4 6 (-137670265682879) box36647_12_gram596 box36647_12_gram599
private theorem box36647_12_gram595_checked : box36647_12_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram594_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram595_run box36647_12_gram595_left_eq box36647_12_gram595_right_eq box36647_12_gram596_checked box36647_12_gram599_checked

private def box36647_12_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram594_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_12_gram600_run0 : Option (Grid 11) := box36647_12_gram600_run0Rows.map Grid.ofRows
private theorem box36647_12_gram600_run0_eq : (box36647_12_gram594_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_12_gram600_run0 := by decide +kernel

private theorem box36647_12_gram600_run : box36647_12_gram594_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_12_gram600_run0 :=
  box36647_12_gram600_run0_eq

def box36647_12_gram600 : Tree 11 := .close 2 0x65424251
private theorem box36647_12_gram600_checked : box36647_12_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram594_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram600_run (by decide +kernel)

def box36647_12_gram594 : Tree 11 := .split 0 0x0 4 5 (13398837472052) box36647_12_gram595 box36647_12_gram600
private theorem box36647_12_gram594_checked : box36647_12_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram593_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram594_run box36647_12_gram594_left_eq box36647_12_gram594_right_eq box36647_12_gram595_checked box36647_12_gram600_checked

private def box36647_12_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram593_right.bind (run row36647Orientation.signs 6 0x654242104051215050424265))).map Grid.toRows)
private def box36647_12_gram601_run0 : Option (Grid 11) := box36647_12_gram601_run0Rows.map Grid.ofRows
private theorem box36647_12_gram601_run0_eq : (box36647_12_gram593_right.bind (run row36647Orientation.signs 6 0x654242104051215050424265)) = box36647_12_gram601_run0 := by decide +kernel

private theorem box36647_12_gram601_run : box36647_12_gram593_right.bind (run row36647Orientation.signs 6 0x654242104051215050424265) = box36647_12_gram601_run0 :=
  box36647_12_gram601_run0_eq

def box36647_12_gram601 : Tree 11 := .close 6 0x654242104051215050424265
private theorem box36647_12_gram601_checked : box36647_12_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram593_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram601_run (by decide +kernel)

def box36647_12_gram593 : Tree 11 := .split 4 0x2154426542514051 4 6 (-125243122861796) box36647_12_gram594 box36647_12_gram601
private theorem box36647_12_gram593_checked : box36647_12_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram592_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram593_run box36647_12_gram593_left_eq box36647_12_gram593_right_eq box36647_12_gram594_checked box36647_12_gram601_checked

private def box36647_12_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram592_right.bind (run row36647Orientation.signs 6 0x52646452426542a6a4654251))).map Grid.toRows)
private def box36647_12_gram602_run0 : Option (Grid 11) := box36647_12_gram602_run0Rows.map Grid.ofRows
private theorem box36647_12_gram602_run0_eq : (box36647_12_gram592_right.bind (run row36647Orientation.signs 6 0x52646452426542a6a4654251)) = box36647_12_gram602_run0 := by decide +kernel

private theorem box36647_12_gram602_run : box36647_12_gram592_right.bind (run row36647Orientation.signs 6 0x52646452426542a6a4654251) = box36647_12_gram602_run0 :=
  box36647_12_gram602_run0_eq

def box36647_12_gram602 : Tree 11 := .close 6 0x52646452426542a6a4654251
private theorem box36647_12_gram602_checked : box36647_12_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram592_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram602_run (by decide +kernel)

def box36647_12_gram592 : Tree 11 := .split 3 0x42a621a5a265 4 5 (25825980293135) box36647_12_gram593 box36647_12_gram602
private theorem box36647_12_gram592_checked : box36647_12_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram591_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram592_run box36647_12_gram592_left_eq box36647_12_gram592_right_eq box36647_12_gram593_checked box36647_12_gram602_checked

private def box36647_12_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram591_right.bind (run row36647Orientation.signs 5 0x76a5a752429621a5a265))).map Grid.toRows)
private def box36647_12_gram603_run0 : Option (Grid 11) := box36647_12_gram603_run0Rows.map Grid.ofRows
private theorem box36647_12_gram603_run0_eq : (box36647_12_gram591_right.bind (run row36647Orientation.signs 5 0x76a5a752429621a5a265)) = box36647_12_gram603_run0 := by decide +kernel

private theorem box36647_12_gram603_run : box36647_12_gram591_right.bind (run row36647Orientation.signs 5 0x76a5a752429621a5a265) = box36647_12_gram603_run0 :=
  box36647_12_gram603_run0_eq

private def box36647_12_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram603_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
private def box36647_12_gram603_left : Option (Grid 11) := box36647_12_gram603_leftRows.map Grid.ofRows
private theorem box36647_12_gram603_left_eq : splitChild? row36647Orientation.signs box36647_12_gram603_run0 0 0 4 5 (25825980293135) false = box36647_12_gram603_left := by decide +kernel

private def box36647_12_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram603_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
private def box36647_12_gram603_right : Option (Grid 11) := box36647_12_gram603_rightRows.map Grid.ofRows
private theorem box36647_12_gram603_right_eq : splitChild? row36647Orientation.signs box36647_12_gram603_run0 0 0 4 5 (25825980293135) true = box36647_12_gram603_right := by decide +kernel

private def box36647_12_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram603_left.bind (run row36647Orientation.signs 2 0x42514051))).map Grid.toRows)
private def box36647_12_gram604_run0 : Option (Grid 11) := box36647_12_gram604_run0Rows.map Grid.ofRows
private theorem box36647_12_gram604_run0_eq : (box36647_12_gram603_left.bind (run row36647Orientation.signs 2 0x42514051)) = box36647_12_gram604_run0 := by decide +kernel

private theorem box36647_12_gram604_run : box36647_12_gram603_left.bind (run row36647Orientation.signs 2 0x42514051) = box36647_12_gram604_run0 :=
  box36647_12_gram604_run0_eq

private def box36647_12_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram604_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram604_left : Option (Grid 11) := box36647_12_gram604_leftRows.map Grid.ofRows
private theorem box36647_12_gram604_left_eq : splitChild? row36647Orientation.signs box36647_12_gram604_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram604_left := by decide +kernel

private def box36647_12_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram604_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram604_right : Option (Grid 11) := box36647_12_gram604_rightRows.map Grid.ofRows
private theorem box36647_12_gram604_right_eq : splitChild? row36647Orientation.signs box36647_12_gram604_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram604_right := by decide +kernel

private theorem box36647_12_gram605_run : box36647_12_gram604_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram604_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram604_left

private def box36647_12_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram604_left 0 0 5 6 (187378836967208) false).map Grid.toRows)
private def box36647_12_gram605_left : Option (Grid 11) := box36647_12_gram605_leftRows.map Grid.ofRows
private theorem box36647_12_gram605_left_eq : splitChild? row36647Orientation.signs box36647_12_gram604_left 0 0 5 6 (187378836967208) false = box36647_12_gram605_left := by decide +kernel

private def box36647_12_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram604_left 0 0 5 6 (187378836967208) true).map Grid.toRows)
private def box36647_12_gram605_right : Option (Grid 11) := box36647_12_gram605_rightRows.map Grid.ofRows
private theorem box36647_12_gram605_right_eq : splitChild? row36647Orientation.signs box36647_12_gram604_left 0 0 5 6 (187378836967208) true = box36647_12_gram605_right := by decide +kernel

private def box36647_12_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram605_left.bind (run row36647Orientation.signs 3 0x9864a2654265))).map Grid.toRows)
private def box36647_12_gram606_run0 : Option (Grid 11) := box36647_12_gram606_run0Rows.map Grid.ofRows
private theorem box36647_12_gram606_run0_eq : (box36647_12_gram605_left.bind (run row36647Orientation.signs 3 0x9864a2654265)) = box36647_12_gram606_run0 := by decide +kernel

private theorem box36647_12_gram606_run : box36647_12_gram605_left.bind (run row36647Orientation.signs 3 0x9864a2654265) = box36647_12_gram606_run0 :=
  box36647_12_gram606_run0_eq

private def box36647_12_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram606_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram606_left : Option (Grid 11) := box36647_12_gram606_leftRows.map Grid.ofRows
private theorem box36647_12_gram606_left_eq : splitChild? row36647Orientation.signs box36647_12_gram606_run0 0 0 4 5 (13398837472052) false = box36647_12_gram606_left := by decide +kernel

private def box36647_12_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram606_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram606_right : Option (Grid 11) := box36647_12_gram606_rightRows.map Grid.ofRows
private theorem box36647_12_gram606_right_eq : splitChild? row36647Orientation.signs box36647_12_gram606_run0 0 0 4 5 (13398837472052) true = box36647_12_gram606_right := by decide +kernel

private def box36647_12_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram606_left.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a0526052405250424210a465426595642154405242515041))).map Grid.toRows)
private def box36647_12_gram607_run0 : Option (Grid 11) := box36647_12_gram607_run0Rows.map Grid.ofRows
private theorem box36647_12_gram607_run0_eq : (box36647_12_gram606_left.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a0526052405250424210a465426595642154405242515041)) = box36647_12_gram607_run0 := by decide +kernel

private def box36647_12_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram607_run0.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a052605240525042))).map Grid.toRows)
private def box36647_12_gram607_run8 : Option (Grid 11) := box36647_12_gram607_run8Rows.map Grid.ofRows
private theorem box36647_12_gram607_run8_eq : (box36647_12_gram607_run0.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a052605240525042)) = box36647_12_gram607_run8 := by decide +kernel

private def box36647_12_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram607_run8.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a08498649054605250424051))).map Grid.toRows)
private def box36647_12_gram607_run16 : Option (Grid 11) := box36647_12_gram607_run16Rows.map Grid.ofRows
private theorem box36647_12_gram607_run16_eq : (box36647_12_gram607_run8.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a08498649054605250424051)) = box36647_12_gram607_run16 := by decide +kernel

private def box36647_12_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram607_run16.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a8))).map Grid.toRows)
private def box36647_12_gram607_run24 : Option (Grid 11) := box36647_12_gram607_run24Rows.map Grid.ofRows
private theorem box36647_12_gram607_run24_eq : (box36647_12_gram607_run16.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a8)) = box36647_12_gram607_run24 := by decide +kernel

private def box36647_12_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram607_run24.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864))).map Grid.toRows)
private def box36647_12_gram607_run32 : Option (Grid 11) := box36647_12_gram607_run32Rows.map Grid.ofRows
private theorem box36647_12_gram607_run32_eq : (box36647_12_gram607_run24.bind (run row36647Orientation.signs 8 0xa210a09898649054a960214040a88096a06586a4a084a9649864)) = box36647_12_gram607_run32 := by decide +kernel

private def box36647_12_gram607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram607_run32.bind (run row36647Orientation.signs 5 0xa210a09898649054a960))).map Grid.toRows)
private def box36647_12_gram607_run40 : Option (Grid 11) := box36647_12_gram607_run40Rows.map Grid.ofRows
private theorem box36647_12_gram607_run40_eq : (box36647_12_gram607_run32.bind (run row36647Orientation.signs 5 0xa210a09898649054a960)) = box36647_12_gram607_run40 := by decide +kernel

private theorem box36647_12_gram607_run : box36647_12_gram606_left.bind (run row36647Orientation.signs 45 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a0526052405250424210a465426595642154405242515041) = box36647_12_gram607_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a0526052405250424210a465426595642154405242515041 box36647_12_gram607_run0_eq (run_from_eq row36647Orientation.signs 8 29 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a052605240525042 box36647_12_gram607_run8_eq (run_from_eq row36647Orientation.signs 8 21 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a08498649054605250424051 box36647_12_gram607_run16_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a8 box36647_12_gram607_run24_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a09898649054a960214040a88096a06586a4a084a9649864 box36647_12_gram607_run32_eq (box36647_12_gram607_run40_eq)))))

def box36647_12_gram607 : Tree 11 := .close 45 0xa210a09898649054a960214040a88096a06586a4a084a9649864956490546452605250425041421040a88096a065a084986490546052504240514210809686a49054a0526052405250424210a465426595642154405242515041
private theorem box36647_12_gram607_checked : box36647_12_gram607.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram606_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram607_run (by decide +kernel)

private def box36647_12_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram606_right.bind (run row36647Orientation.signs 2 0x52644251))).map Grid.toRows)
private def box36647_12_gram608_run0 : Option (Grid 11) := box36647_12_gram608_run0Rows.map Grid.ofRows
private theorem box36647_12_gram608_run0_eq : (box36647_12_gram606_right.bind (run row36647Orientation.signs 2 0x52644251)) = box36647_12_gram608_run0 := by decide +kernel

private theorem box36647_12_gram608_run : box36647_12_gram606_right.bind (run row36647Orientation.signs 2 0x52644251) = box36647_12_gram608_run0 :=
  box36647_12_gram608_run0_eq

def box36647_12_gram608 : Tree 11 := .close 2 0x52644251
private theorem box36647_12_gram608_checked : box36647_12_gram608.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram606_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram608_run (by decide +kernel)

def box36647_12_gram606 : Tree 11 := .split 3 0x9864a2654265 4 5 (13398837472052) box36647_12_gram607 box36647_12_gram608
private theorem box36647_12_gram606_checked : box36647_12_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram605_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram606_run box36647_12_gram606_left_eq box36647_12_gram606_right_eq box36647_12_gram607_checked box36647_12_gram608_checked

private def box36647_12_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram605_right.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752327072a5a765a4657465a26542659564))).map Grid.toRows)
private def box36647_12_gram609_run0 : Option (Grid 11) := box36647_12_gram609_run0Rows.map Grid.ofRows
private theorem box36647_12_gram609_run0_eq : (box36647_12_gram605_right.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752327072a5a765a4657465a26542659564)) = box36647_12_gram609_run0 := by decide +kernel

private def box36647_12_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram609_run0.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752))).map Grid.toRows)
private def box36647_12_gram609_run8 : Option (Grid 11) := box36647_12_gram609_run8Rows.map Grid.ofRows
private theorem box36647_12_gram609_run8_eq : (box36647_12_gram609_run0.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752)) = box36647_12_gram609_run8 := by decide +kernel

private def box36647_12_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram609_run8.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a1756175))).map Grid.toRows)
private def box36647_12_gram609_run16 : Option (Grid 11) := box36647_12_gram609_run16Rows.map Grid.ofRows
private theorem box36647_12_gram609_run16_eq : (box36647_12_gram609_run8.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a1756175)) = box36647_12_gram609_run16 := by decide +kernel

private def box36647_12_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram609_run16.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a1752175716563726152))).map Grid.toRows)
private def box36647_12_gram609_run24 : Option (Grid 11) := box36647_12_gram609_run24Rows.map Grid.ofRows
private theorem box36647_12_gram609_run24_eq : (box36647_12_gram609_run16.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a1752175716563726152)) = box36647_12_gram609_run24 := by decide +kernel

private def box36647_12_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram609_run24.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a3617041))).map Grid.toRows)
private def box36647_12_gram609_run32 : Option (Grid 11) := box36647_12_gram609_run32Rows.map Grid.ofRows
private theorem box36647_12_gram609_run32_eq : (box36647_12_gram609_run24.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a3617041)) = box36647_12_gram609_run32 := by decide +kernel

private def box36647_12_gram609_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram609_run32.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043))).map Grid.toRows)
private def box36647_12_gram609_run40 : Option (Grid 11) := box36647_12_gram609_run40Rows.map Grid.ofRows
private theorem box36647_12_gram609_run40_eq : (box36647_12_gram609_run32.bind (run row36647Orientation.signs 8 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043)) = box36647_12_gram609_run40 := by decide +kernel

private def box36647_12_gram609_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram609_run40.bind (run row36647Orientation.signs 7 0x42a882a787a3824332a1a3614231))).map Grid.toRows)
private def box36647_12_gram609_run48 : Option (Grid 11) := box36647_12_gram609_run48Rows.map Grid.ofRows
private theorem box36647_12_gram609_run48_eq : (box36647_12_gram609_run40.bind (run row36647Orientation.signs 7 0x42a882a787a3824332a1a3614231)) = box36647_12_gram609_run48 := by decide +kernel

private theorem box36647_12_gram609_run : box36647_12_gram605_right.bind (run row36647Orientation.signs 55 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752327072a5a765a4657465a26542659564) = box36647_12_gram609_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752327072a5a765a4657465a26542659564 box36647_12_gram609_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752 box36647_12_gram609_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a1756175 box36647_12_gram609_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a1752175716563726152 box36647_12_gram609_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a3617041 box36647_12_gram609_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043 box36647_12_gram609_run40_eq (box36647_12_gram609_run48_eq))))))

def box36647_12_gram609 : Tree 11 := .close 55 0x42a882a787a3824332a1a361423132708230312043a8a175716570638043a37263726072615263a132a1a36170413270312043a8a175217571656372615232a17041a321317621767495a175617571656372615276a521a5a17571a2a752327072a5a765a4657465a26542659564
private theorem box36647_12_gram609_checked : box36647_12_gram609.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram605_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram609_run (by decide +kernel)

def box36647_12_gram605 : Tree 11 := .split 0 0x0 5 6 (187378836967208) box36647_12_gram606 box36647_12_gram609
private theorem box36647_12_gram605_checked : box36647_12_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram604_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram605_run box36647_12_gram605_left_eq box36647_12_gram605_right_eq box36647_12_gram606_checked box36647_12_gram609_checked

private theorem box36647_12_gram610_run : box36647_12_gram604_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram604_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram604_right

private def box36647_12_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram604_right 0 0 5 6 (187378836967208) false).map Grid.toRows)
private def box36647_12_gram610_left : Option (Grid 11) := box36647_12_gram610_leftRows.map Grid.ofRows
private theorem box36647_12_gram610_left_eq : splitChild? row36647Orientation.signs box36647_12_gram604_right 0 0 5 6 (187378836967208) false = box36647_12_gram610_left := by decide +kernel

private def box36647_12_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram604_right 0 0 5 6 (187378836967208) true).map Grid.toRows)
private def box36647_12_gram610_right : Option (Grid 11) := box36647_12_gram610_rightRows.map Grid.ofRows
private theorem box36647_12_gram610_right_eq : splitChild? row36647Orientation.signs box36647_12_gram604_right 0 0 5 6 (187378836967208) true = box36647_12_gram610_right := by decide +kernel

private def box36647_12_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram610_left.bind (run row36647Orientation.signs 6 0x654242104051215050424265))).map Grid.toRows)
private def box36647_12_gram611_run0 : Option (Grid 11) := box36647_12_gram611_run0Rows.map Grid.ofRows
private theorem box36647_12_gram611_run0_eq : (box36647_12_gram610_left.bind (run row36647Orientation.signs 6 0x654242104051215050424265)) = box36647_12_gram611_run0 := by decide +kernel

private theorem box36647_12_gram611_run : box36647_12_gram610_left.bind (run row36647Orientation.signs 6 0x654242104051215050424265) = box36647_12_gram611_run0 :=
  box36647_12_gram611_run0_eq

def box36647_12_gram611 : Tree 11 := .close 6 0x654242104051215050424265
private theorem box36647_12_gram611_checked : box36647_12_gram611.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram610_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram611_run (by decide +kernel)

private def box36647_12_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram610_right.bind (run row36647Orientation.signs 7 0x5264546242104051215050424265))).map Grid.toRows)
private def box36647_12_gram612_run0 : Option (Grid 11) := box36647_12_gram612_run0Rows.map Grid.ofRows
private theorem box36647_12_gram612_run0_eq : (box36647_12_gram610_right.bind (run row36647Orientation.signs 7 0x5264546242104051215050424265)) = box36647_12_gram612_run0 := by decide +kernel

private theorem box36647_12_gram612_run : box36647_12_gram610_right.bind (run row36647Orientation.signs 7 0x5264546242104051215050424265) = box36647_12_gram612_run0 :=
  box36647_12_gram612_run0_eq

def box36647_12_gram612 : Tree 11 := .close 7 0x5264546242104051215050424265
private theorem box36647_12_gram612_checked : box36647_12_gram612.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram610_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram612_run (by decide +kernel)

def box36647_12_gram610 : Tree 11 := .split 0 0x0 5 6 (187378836967208) box36647_12_gram611 box36647_12_gram612
private theorem box36647_12_gram610_checked : box36647_12_gram610.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram604_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram610_run box36647_12_gram610_left_eq box36647_12_gram610_right_eq box36647_12_gram611_checked box36647_12_gram612_checked

def box36647_12_gram604 : Tree 11 := .split 2 0x42514051 4 6 (-125243122861796) box36647_12_gram605 box36647_12_gram610
private theorem box36647_12_gram604_checked : box36647_12_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram603_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram604_run box36647_12_gram604_left_eq box36647_12_gram604_right_eq box36647_12_gram605_checked box36647_12_gram610_checked

private def box36647_12_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram603_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_12_gram613_run0 : Option (Grid 11) := box36647_12_gram613_run0Rows.map Grid.ofRows
private theorem box36647_12_gram613_run0_eq : (box36647_12_gram603_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram613_run0 := by decide +kernel

private theorem box36647_12_gram613_run : box36647_12_gram603_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram613_run0 :=
  box36647_12_gram613_run0_eq

private def box36647_12_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram613_run0 0 0 4 6 (-125243122861796) false).map Grid.toRows)
private def box36647_12_gram613_left : Option (Grid 11) := box36647_12_gram613_leftRows.map Grid.ofRows
private theorem box36647_12_gram613_left_eq : splitChild? row36647Orientation.signs box36647_12_gram613_run0 0 0 4 6 (-125243122861796) false = box36647_12_gram613_left := by decide +kernel

private def box36647_12_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram613_run0 0 0 4 6 (-125243122861796) true).map Grid.toRows)
private def box36647_12_gram613_right : Option (Grid 11) := box36647_12_gram613_rightRows.map Grid.ofRows
private theorem box36647_12_gram613_right_eq : splitChild? row36647Orientation.signs box36647_12_gram613_run0 0 0 4 6 (-125243122861796) true = box36647_12_gram613_right := by decide +kernel

private def box36647_12_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram613_left.bind (run row36647Orientation.signs 8 0x52414296219592649154956264526542429692769264925464527642425142962176619492546152764242969254915474624276749574659564))).map Grid.toRows)
private def box36647_12_gram614_run0 : Option (Grid 11) := box36647_12_gram614_run0Rows.map Grid.ofRows
private theorem box36647_12_gram614_run0_eq : (box36647_12_gram613_left.bind (run row36647Orientation.signs 8 0x52414296219592649154956264526542429692769264925464527642425142962176619492546152764242969254915474624276749574659564)) = box36647_12_gram614_run0 := by decide +kernel

private def box36647_12_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram614_run0.bind (run row36647Orientation.signs 8 0x524142962195926491549562645265424296927692649254645276424251429621766194925461527642))).map Grid.toRows)
private def box36647_12_gram614_run8 : Option (Grid 11) := box36647_12_gram614_run8Rows.map Grid.ofRows
private theorem box36647_12_gram614_run8_eq : (box36647_12_gram614_run0.bind (run row36647Orientation.signs 8 0x524142962195926491549562645265424296927692649254645276424251429621766194925461527642)) = box36647_12_gram614_run8 := by decide +kernel

private def box36647_12_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram614_run8.bind (run row36647Orientation.signs 8 0x5241429621959264915495626452654242969276926492546452))).map Grid.toRows)
private def box36647_12_gram614_run16 : Option (Grid 11) := box36647_12_gram614_run16Rows.map Grid.ofRows
private theorem box36647_12_gram614_run16_eq : (box36647_12_gram614_run8.bind (run row36647Orientation.signs 8 0x5241429621959264915495626452654242969276926492546452)) = box36647_12_gram614_run16 := by decide +kernel

private def box36647_12_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram614_run16.bind (run row36647Orientation.signs 5 0x52414296219592649154))).map Grid.toRows)
private def box36647_12_gram614_run24 : Option (Grid 11) := box36647_12_gram614_run24Rows.map Grid.ofRows
private theorem box36647_12_gram614_run24_eq : (box36647_12_gram614_run16.bind (run row36647Orientation.signs 5 0x52414296219592649154)) = box36647_12_gram614_run24 := by decide +kernel

private theorem box36647_12_gram614_run : box36647_12_gram613_left.bind (run row36647Orientation.signs 29 0x52414296219592649154956264526542429692769264925464527642425142962176619492546152764242969254915474624276749574659564) = box36647_12_gram614_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x52414296219592649154956264526542429692769264925464527642425142962176619492546152764242969254915474624276749574659564 box36647_12_gram614_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x524142962195926491549562645265424296927692649254645276424251429621766194925461527642 box36647_12_gram614_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x5241429621959264915495626452654242969276926492546452 box36647_12_gram614_run16_eq (box36647_12_gram614_run24_eq)))

def box36647_12_gram614 : Tree 11 := .close 29 0x52414296219592649154956264526542429692769264925464527642425142962176619492546152764242969254915474624276749574659564
private theorem box36647_12_gram614_checked : box36647_12_gram614.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram613_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram614_run (by decide +kernel)

private def box36647_12_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram613_right.bind (run row36647Orientation.signs 4 0x6542427674959564))).map Grid.toRows)
private def box36647_12_gram615_run0 : Option (Grid 11) := box36647_12_gram615_run0Rows.map Grid.ofRows
private theorem box36647_12_gram615_run0_eq : (box36647_12_gram613_right.bind (run row36647Orientation.signs 4 0x6542427674959564)) = box36647_12_gram615_run0 := by decide +kernel

private theorem box36647_12_gram615_run : box36647_12_gram613_right.bind (run row36647Orientation.signs 4 0x6542427674959564) = box36647_12_gram615_run0 :=
  box36647_12_gram615_run0_eq

def box36647_12_gram615 : Tree 11 := .close 4 0x6542427674959564
private theorem box36647_12_gram615_checked : box36647_12_gram615.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram613_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram615_run (by decide +kernel)

def box36647_12_gram613 : Tree 11 := .split 1 0x4251 4 6 (-125243122861796) box36647_12_gram614 box36647_12_gram615
private theorem box36647_12_gram613_checked : box36647_12_gram613.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram603_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram613_run box36647_12_gram613_left_eq box36647_12_gram613_right_eq box36647_12_gram614_checked box36647_12_gram615_checked

def box36647_12_gram603 : Tree 11 := .split 5 0x76a5a752429621a5a265 4 5 (25825980293135) box36647_12_gram604 box36647_12_gram613
private theorem box36647_12_gram603_checked : box36647_12_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram591_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram603_run box36647_12_gram603_left_eq box36647_12_gram603_right_eq box36647_12_gram604_checked box36647_12_gram613_checked

def box36647_12_gram591 : Tree 11 := .split 0 0x0 5 6 (174951694146125) box36647_12_gram592 box36647_12_gram603
theorem box36647_12_gram591_checked : box36647_12_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram483_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram591_run box36647_12_gram591_left_eq box36647_12_gram591_right_eq box36647_12_gram592_checked box36647_12_gram603_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
