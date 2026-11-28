module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_27_gram586_run : box30328_27_gram585_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram585_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram585_left

private def box30328_27_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram585_left 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram586_left : Option (Grid 12) := box30328_27_gram586_leftRows.map Grid.ofRows
private theorem box30328_27_gram586_left_eq : splitChild? row30328Orientation.signs box30328_27_gram585_left 0 0 5 7 (-90521301504966) false = box30328_27_gram586_left := by decide +kernel

private def box30328_27_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram585_left 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram586_right : Option (Grid 12) := box30328_27_gram586_rightRows.map Grid.ofRows
private theorem box30328_27_gram586_right_eq : splitChild? row30328Orientation.signs box30328_27_gram585_left 0 0 5 7 (-90521301504966) true = box30328_27_gram586_right := by decide +kernel

private def box30328_27_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram586_left.bind (run row30328Orientation.signs 6 0x72b5b2a66052a6b765b7ba75))).map Grid.toRows)
private def box30328_27_gram587_run0 : Option (Grid 12) := box30328_27_gram587_run0Rows.map Grid.ofRows
private theorem box30328_27_gram587_run0_eq : (box30328_27_gram586_left.bind (run row30328Orientation.signs 6 0x72b5b2a66052a6b765b7ba75)) = box30328_27_gram587_run0 := by decide +kernel

private theorem box30328_27_gram587_run : box30328_27_gram586_left.bind (run row30328Orientation.signs 6 0x72b5b2a66052a6b765b7ba75) = box30328_27_gram587_run0 :=
  box30328_27_gram587_run0_eq

private def box30328_27_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram587_run0 0 0 0 5 (186368748198401) false).map Grid.toRows)
private def box30328_27_gram587_left : Option (Grid 12) := box30328_27_gram587_leftRows.map Grid.ofRows
private theorem box30328_27_gram587_left_eq : splitChild? row30328Orientation.signs box30328_27_gram587_run0 0 0 0 5 (186368748198401) false = box30328_27_gram587_left := by decide +kernel

private def box30328_27_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram587_run0 0 0 0 5 (186368748198401) true).map Grid.toRows)
private def box30328_27_gram587_right : Option (Grid 12) := box30328_27_gram587_rightRows.map Grid.ofRows
private theorem box30328_27_gram587_right_eq : splitChild? row30328Orientation.signs box30328_27_gram587_run0 0 0 0 5 (186368748198401) true = box30328_27_gram587_right := by decide +kernel

private def box30328_27_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram587_left.bind (run row30328Orientation.signs 21 0x10a5a075a165506270516570756071607650615065207120a076a6b571a5a165a0656152605265702150))).map Grid.toRows)
private def box30328_27_gram588_run0 : Option (Grid 12) := box30328_27_gram588_run0Rows.map Grid.ofRows
private theorem box30328_27_gram588_run0_eq : (box30328_27_gram587_left.bind (run row30328Orientation.signs 21 0x10a5a075a165506270516570756071607650615065207120a076a6b571a5a165a0656152605265702150)) = box30328_27_gram588_run0 := by decide +kernel

private theorem box30328_27_gram588_run : box30328_27_gram587_left.bind (run row30328Orientation.signs 21 0x10a5a075a165506270516570756071607650615065207120a076a6b571a5a165a0656152605265702150) = box30328_27_gram588_run0 :=
  box30328_27_gram588_run0_eq

def box30328_27_gram588 : Tree 12 := .close 21 0x10a5a075a165506270516570756071607650615065207120a076a6b571a5a165a0656152605265702150
private theorem box30328_27_gram588_checked : box30328_27_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram587_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram588_run (by decide +kernel)

private def box30328_27_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram587_right.bind (run row30328Orientation.signs 3 0x6120a1522150))).map Grid.toRows)
private def box30328_27_gram589_run0 : Option (Grid 12) := box30328_27_gram589_run0Rows.map Grid.ofRows
private theorem box30328_27_gram589_run0_eq : (box30328_27_gram587_right.bind (run row30328Orientation.signs 3 0x6120a1522150)) = box30328_27_gram589_run0 := by decide +kernel

private theorem box30328_27_gram589_run : box30328_27_gram587_right.bind (run row30328Orientation.signs 3 0x6120a1522150) = box30328_27_gram589_run0 :=
  box30328_27_gram589_run0_eq

private def box30328_27_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram589_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
private def box30328_27_gram589_left : Option (Grid 12) := box30328_27_gram589_leftRows.map Grid.ofRows
private theorem box30328_27_gram589_left_eq : splitChild? row30328Orientation.signs box30328_27_gram589_run0 0 0 0 7 (50821322375375) false = box30328_27_gram589_left := by decide +kernel

private def box30328_27_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram589_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
private def box30328_27_gram589_right : Option (Grid 12) := box30328_27_gram589_rightRows.map Grid.ofRows
private theorem box30328_27_gram589_right_eq : splitChild? row30328Orientation.signs box30328_27_gram589_run0 0 0 0 7 (50821322375375) true = box30328_27_gram589_right := by decide +kernel

private def box30328_27_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram589_left.bind (run row30328Orientation.signs 2 0x71a57120))).map Grid.toRows)
private def box30328_27_gram590_run0 : Option (Grid 12) := box30328_27_gram590_run0Rows.map Grid.ofRows
private theorem box30328_27_gram590_run0_eq : (box30328_27_gram589_left.bind (run row30328Orientation.signs 2 0x71a57120)) = box30328_27_gram590_run0 := by decide +kernel

private theorem box30328_27_gram590_run : box30328_27_gram589_left.bind (run row30328Orientation.signs 2 0x71a57120) = box30328_27_gram590_run0 :=
  box30328_27_gram590_run0_eq

private def box30328_27_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram590_run0 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram590_left : Option (Grid 12) := box30328_27_gram590_leftRows.map Grid.ofRows
private theorem box30328_27_gram590_left_eq : splitChild? row30328Orientation.signs box30328_27_gram590_run0 0 0 5 7 (-109254211752407) false = box30328_27_gram590_left := by decide +kernel

private def box30328_27_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram590_run0 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram590_right : Option (Grid 12) := box30328_27_gram590_rightRows.map Grid.ofRows
private theorem box30328_27_gram590_right_eq : splitChild? row30328Orientation.signs box30328_27_gram590_run0 0 0 5 7 (-109254211752407) true = box30328_27_gram590_right := by decide +kernel

private def box30328_27_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram590_left.bind (run row30328Orientation.signs 7 0x7150712072a671a5a15221707250))).map Grid.toRows)
private def box30328_27_gram591_run0 : Option (Grid 12) := box30328_27_gram591_run0Rows.map Grid.ofRows
private theorem box30328_27_gram591_run0_eq : (box30328_27_gram590_left.bind (run row30328Orientation.signs 7 0x7150712072a671a5a15221707250)) = box30328_27_gram591_run0 := by decide +kernel

private theorem box30328_27_gram591_run : box30328_27_gram590_left.bind (run row30328Orientation.signs 7 0x7150712072a671a5a15221707250) = box30328_27_gram591_run0 :=
  box30328_27_gram591_run0_eq

def box30328_27_gram591 : Tree 12 := .close 7 0x7150712072a671a5a15221707250
private theorem box30328_27_gram591_checked : box30328_27_gram591.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram590_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram591_run (by decide +kernel)

private def box30328_27_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram590_right.bind (run row30328Orientation.signs 2 0x50626570))).map Grid.toRows)
private def box30328_27_gram592_run0 : Option (Grid 12) := box30328_27_gram592_run0Rows.map Grid.ofRows
private theorem box30328_27_gram592_run0_eq : (box30328_27_gram590_right.bind (run row30328Orientation.signs 2 0x50626570)) = box30328_27_gram592_run0 := by decide +kernel

private theorem box30328_27_gram592_run : box30328_27_gram590_right.bind (run row30328Orientation.signs 2 0x50626570) = box30328_27_gram592_run0 :=
  box30328_27_gram592_run0_eq

def box30328_27_gram592 : Tree 12 := .close 2 0x50626570
private theorem box30328_27_gram592_checked : box30328_27_gram592.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram590_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram592_run (by decide +kernel)

def box30328_27_gram590 : Tree 12 := .split 2 0x71a57120 5 7 (-109254211752407) box30328_27_gram591 box30328_27_gram592
private theorem box30328_27_gram590_checked : box30328_27_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram589_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram590_run box30328_27_gram590_left_eq box30328_27_gram590_right_eq box30328_27_gram591_checked box30328_27_gram592_checked

private theorem box30328_27_gram593_run : box30328_27_gram589_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram589_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram589_right

private def box30328_27_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram589_right 0 0 5 7 (-109254211752407) false).map Grid.toRows)
private def box30328_27_gram593_left : Option (Grid 12) := box30328_27_gram593_leftRows.map Grid.ofRows
private theorem box30328_27_gram593_left_eq : splitChild? row30328Orientation.signs box30328_27_gram589_right 0 0 5 7 (-109254211752407) false = box30328_27_gram593_left := by decide +kernel

private def box30328_27_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram589_right 0 0 5 7 (-109254211752407) true).map Grid.toRows)
private def box30328_27_gram593_right : Option (Grid 12) := box30328_27_gram593_rightRows.map Grid.ofRows
private theorem box30328_27_gram593_right_eq : splitChild? row30328Orientation.signs box30328_27_gram589_right 0 0 5 7 (-109254211752407) true = box30328_27_gram593_right := by decide +kernel

private def box30328_27_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram593_left.bind (run row30328Orientation.signs 14 0x71a5a152217092a6a2b572b5b1a571a5a15265b7b3a7b2a6a2b5ba75))).map Grid.toRows)
private def box30328_27_gram594_run0 : Option (Grid 12) := box30328_27_gram594_run0Rows.map Grid.ofRows
private theorem box30328_27_gram594_run0_eq : (box30328_27_gram593_left.bind (run row30328Orientation.signs 14 0x71a5a152217092a6a2b572b5b1a571a5a15265b7b3a7b2a6a2b5ba75)) = box30328_27_gram594_run0 := by decide +kernel

private theorem box30328_27_gram594_run : box30328_27_gram593_left.bind (run row30328Orientation.signs 14 0x71a5a152217092a6a2b572b5b1a571a5a15265b7b3a7b2a6a2b5ba75) = box30328_27_gram594_run0 :=
  box30328_27_gram594_run0_eq

private def box30328_27_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram594_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
private def box30328_27_gram594_left : Option (Grid 12) := box30328_27_gram594_leftRows.map Grid.ofRows
private theorem box30328_27_gram594_left_eq : splitChild? row30328Orientation.signs box30328_27_gram594_run0 0 0 0 5 (197664367016987) false = box30328_27_gram594_left := by decide +kernel

private def box30328_27_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram594_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
private def box30328_27_gram594_right : Option (Grid 12) := box30328_27_gram594_rightRows.map Grid.ofRows
private theorem box30328_27_gram594_right_eq : splitChild? row30328Orientation.signs box30328_27_gram594_run0 0 0 0 5 (197664367016987) true = box30328_27_gram594_right := by decide +kernel

private def box30328_27_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram594_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_27_gram595_run0 : Option (Grid 12) := box30328_27_gram595_run0Rows.map Grid.ofRows
private theorem box30328_27_gram595_run0_eq : (box30328_27_gram594_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_27_gram595_run0 := by decide +kernel

private theorem box30328_27_gram595_run : box30328_27_gram594_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_27_gram595_run0 :=
  box30328_27_gram595_run0_eq

def box30328_27_gram595 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_27_gram595_checked : box30328_27_gram595.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram594_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram595_run (by decide +kernel)

private def box30328_27_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram594_right.bind (run row30328Orientation.signs 32 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052a051b275a175a072b07171207210b0522150))).map Grid.toRows)
private def box30328_27_gram596_run0 : Option (Grid 12) := box30328_27_gram596_run0Rows.map Grid.ofRows
private theorem box30328_27_gram596_run0_eq : (box30328_27_gram594_right.bind (run row30328Orientation.signs 32 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052a051b275a175a072b07171207210b0522150)) = box30328_27_gram596_run0 := by decide +kernel

private def box30328_27_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram596_run0.bind (run row30328Orientation.signs 20 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072))).map Grid.toRows)
private def box30328_27_gram596_run32 : Option (Grid 12) := box30328_27_gram596_run32Rows.map Grid.ofRows
private theorem box30328_27_gram596_run32_eq : (box30328_27_gram596_run0.bind (run row30328Orientation.signs 20 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072)) = box30328_27_gram596_run32 := by decide +kernel

private theorem box30328_27_gram596_run : box30328_27_gram594_right.bind (run row30328Orientation.signs 52 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052a051b275a175a072b07171207210b0522150) = box30328_27_gram596_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052a051b275a175a072b07171207210b0522150 box30328_27_gram596_run0_eq (box30328_27_gram596_run32_eq)

private def box30328_27_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram596_run32 0 0 0 7 (62116941193960) false).map Grid.toRows)
private def box30328_27_gram596_left : Option (Grid 12) := box30328_27_gram596_leftRows.map Grid.ofRows
private theorem box30328_27_gram596_left_eq : splitChild? row30328Orientation.signs box30328_27_gram596_run32 0 0 0 7 (62116941193960) false = box30328_27_gram596_left := by decide +kernel

private def box30328_27_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram596_run32 0 0 0 7 (62116941193960) true).map Grid.toRows)
private def box30328_27_gram596_right : Option (Grid 12) := box30328_27_gram596_rightRows.map Grid.ofRows
private theorem box30328_27_gram596_right_eq : splitChild? row30328Orientation.signs box30328_27_gram596_run32 0 0 0 7 (62116941193960) true = box30328_27_gram596_right := by decide +kernel

private def box30328_27_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram596_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_27_gram597_run0 : Option (Grid 12) := box30328_27_gram597_run0Rows.map Grid.ofRows
private theorem box30328_27_gram597_run0_eq : (box30328_27_gram596_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_27_gram597_run0 := by decide +kernel

private theorem box30328_27_gram597_run : box30328_27_gram596_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_27_gram597_run0 :=
  box30328_27_gram597_run0_eq

def box30328_27_gram597 : Tree 12 := .close 3 0x217072507150
private theorem box30328_27_gram597_checked : box30328_27_gram597.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram596_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram597_run (by decide +kernel)

private def box30328_27_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram596_right.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370652063b8a8b782b6b376b275a175876586738073a0726072b052b071a05171b072a06370652063b8b376b275a175876586736072b052a05171b072a063706520))).map Grid.toRows)
private def box30328_27_gram598_run0 : Option (Grid 12) := box30328_27_gram598_run0Rows.map Grid.ofRows
private theorem box30328_27_gram598_run0_eq : (box30328_27_gram596_right.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370652063b8a8b782b6b376b275a175876586738073a0726072b052b071a05171b072a06370652063b8b376b275a175876586736072b052a05171b072a063706520)) = box30328_27_gram598_run0 := by decide +kernel

private def box30328_27_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram598_run0.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370))).map Grid.toRows)
private def box30328_27_gram598_run32 : Option (Grid 12) := box30328_27_gram598_run32Rows.map Grid.ofRows
private theorem box30328_27_gram598_run32_eq : (box30328_27_gram598_run0.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370)) = box30328_27_gram598_run32 := by decide +kernel

private def box30328_27_gram598_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram598_run32.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a175876586738073))).map Grid.toRows)
private def box30328_27_gram598_run64 : Option (Grid 12) := box30328_27_gram598_run64Rows.map Grid.ofRows
private theorem box30328_27_gram598_run64_eq : (box30328_27_gram598_run32.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a175876586738073)) = box30328_27_gram598_run64 := by decide +kernel

private def box30328_27_gram598_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram598_run64.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a0))).map Grid.toRows)
private def box30328_27_gram598_run96 : Option (Grid 12) := box30328_27_gram598_run96Rows.map Grid.ofRows
private theorem box30328_27_gram598_run96_eq : (box30328_27_gram598_run64.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a0)) = box30328_27_gram598_run96 := by decide +kernel

private def box30328_27_gram598_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram598_run96.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285))).map Grid.toRows)
private def box30328_27_gram598_run128 : Option (Grid 12) := box30328_27_gram598_run128Rows.map Grid.ofRows
private theorem box30328_27_gram598_run128_eq : (box30328_27_gram598_run96.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285)) = box30328_27_gram598_run128 := by decide +kernel

private def box30328_27_gram598_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram598_run128.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a063702170))).map Grid.toRows)
private def box30328_27_gram598_run160 : Option (Grid 12) := box30328_27_gram598_run160Rows.map Grid.ofRows
private theorem box30328_27_gram598_run160_eq : (box30328_27_gram598_run128.bind (run row30328Orientation.signs 32 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a063702170)) = box30328_27_gram598_run160 := by decide +kernel

private def box30328_27_gram598_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram598_run160.bind (run row30328Orientation.signs 11 0x98419821217098b682b692a67285819491848673a672))).map Grid.toRows)
private def box30328_27_gram598_run192 : Option (Grid 12) := box30328_27_gram598_run192Rows.map Grid.ofRows
private theorem box30328_27_gram598_run192_eq : (box30328_27_gram598_run160.bind (run row30328Orientation.signs 11 0x98419821217098b682b692a67285819491848673a672)) = box30328_27_gram598_run192 := by decide +kernel

private theorem box30328_27_gram598_run : box30328_27_gram596_right.bind (run row30328Orientation.signs 203 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370652063b8a8b782b6b376b275a175876586738073a0726072b052b071a05171b072a06370652063b8b376b275a175876586736072b052a05171b072a063706520) = box30328_27_gram598_run192 :=
  run_from_eq row30328Orientation.signs 32 171 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370652063b8a8b782b6b376b275a175876586738073a0726072b052b071a05171b072a06370652063b8b376b275a175876586736072b052a05171b072a063706520 box30328_27_gram598_run0_eq (run_from_eq row30328Orientation.signs 32 139 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370 box30328_27_gram598_run32_eq (run_from_eq row30328Orientation.signs 32 107 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a175876586738073 box30328_27_gram598_run64_eq (run_from_eq row30328Orientation.signs 32 75 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a0 box30328_27_gram598_run96_eq (run_from_eq row30328Orientation.signs 32 43 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285 box30328_27_gram598_run128_eq (run_from_eq row30328Orientation.signs 32 11 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a063702170 box30328_27_gram598_run160_eq (box30328_27_gram598_run192_eq))))))

def box30328_27_gram598 : Tree 12 := .close 203 0x98419821217098b682b692a67285819491848673a67291728172875282a072a0637021708730712063b8a8b798b682b692a6b376728581948673807397a280a2a8729172a07260728752a051a6b082a072a0637021708730712063b8a8b798b682b692a6b3767285a17587658673807397a280a2a0726072b052b071a051a6b082a072a0637087306520712063b8a8b782b6b3767285b275a1758765867380a2a0726072b052b071a05182a072a0637087306520712063b8a8b782b6b3767285b275a17587658673807380a2a0726072a05171b082a072a063708730652063b8a8b782b6b3767285a17587658673807380a26072b052a05171b082a072a063708730652063b8a8b782b6b376b275a17587658673807380a2a0726072b052a832b071a05171b082a072a0637032708730652063b8a8b7a3b782b6b376b275a17587658673807380a26072b052a05171b082a072a06370652063b8a8b782b6b376b275a175876586738073a0726072b052b071a05171b072a06370652063b8b376b275a175876586736072b052a05171b072a063706520
private theorem box30328_27_gram598_checked : box30328_27_gram598.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram596_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram598_run (by decide +kernel)

def box30328_27_gram596 : Tree 12 := .split 52 0xb275a17587656372a0726072b07171b072a0327065206072b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052b071a051b275a17571b072a0a072b052b071a051b275a17571b072a0b052a051b275a175a072b07171207210b0522150 0 7 (62116941193960) box30328_27_gram597 box30328_27_gram598
private theorem box30328_27_gram596_checked : box30328_27_gram596.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram594_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram596_run box30328_27_gram596_left_eq box30328_27_gram596_right_eq box30328_27_gram597_checked box30328_27_gram598_checked

def box30328_27_gram594 : Tree 12 := .split 14 0x71a5a152217092a6a2b572b5b1a571a5a15265b7b3a7b2a6a2b5ba75 0 5 (197664367016987) box30328_27_gram595 box30328_27_gram596
private theorem box30328_27_gram594_checked : box30328_27_gram594.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram593_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram594_run box30328_27_gram594_left_eq box30328_27_gram594_right_eq box30328_27_gram595_checked box30328_27_gram596_checked

private def box30328_27_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram593_right.bind (run row30328Orientation.signs 20 0x107550627152502165702170725072b571a5b265a165506260526570617065b765a7b2a671a5ba75))).map Grid.toRows)
private def box30328_27_gram599_run0 : Option (Grid 12) := box30328_27_gram599_run0Rows.map Grid.ofRows
private theorem box30328_27_gram599_run0_eq : (box30328_27_gram593_right.bind (run row30328Orientation.signs 20 0x107550627152502165702170725072b571a5b265a165506260526570617065b765a7b2a671a5ba75)) = box30328_27_gram599_run0 := by decide +kernel

private theorem box30328_27_gram599_run : box30328_27_gram593_right.bind (run row30328Orientation.signs 20 0x107550627152502165702170725072b571a5b265a165506260526570617065b765a7b2a671a5ba75) = box30328_27_gram599_run0 :=
  box30328_27_gram599_run0_eq

def box30328_27_gram599 : Tree 12 := .close 20 0x107550627152502165702170725072b571a5b265a165506260526570617065b765a7b2a671a5ba75
private theorem box30328_27_gram599_checked : box30328_27_gram599.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram593_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram599_run (by decide +kernel)

def box30328_27_gram593 : Tree 12 := .split 0 0x0 5 7 (-109254211752407) box30328_27_gram594 box30328_27_gram599
private theorem box30328_27_gram593_checked : box30328_27_gram593.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram589_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram593_run box30328_27_gram593_left_eq box30328_27_gram593_right_eq box30328_27_gram594_checked box30328_27_gram599_checked

def box30328_27_gram589 : Tree 12 := .split 3 0x6120a1522150 0 7 (50821322375375) box30328_27_gram590 box30328_27_gram593
private theorem box30328_27_gram589_checked : box30328_27_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram587_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram589_run box30328_27_gram589_left_eq box30328_27_gram589_right_eq box30328_27_gram590_checked box30328_27_gram593_checked

def box30328_27_gram587 : Tree 12 := .split 6 0x72b5b2a66052a6b765b7ba75 0 5 (186368748198401) box30328_27_gram588 box30328_27_gram589
private theorem box30328_27_gram587_checked : box30328_27_gram587.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram586_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram587_run box30328_27_gram587_left_eq box30328_27_gram587_right_eq box30328_27_gram588_checked box30328_27_gram589_checked

private def box30328_27_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram586_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_27_gram600_run0 : Option (Grid 12) := box30328_27_gram600_run0Rows.map Grid.ofRows
private theorem box30328_27_gram600_run0_eq : (box30328_27_gram586_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_27_gram600_run0 := by decide +kernel

private theorem box30328_27_gram600_run : box30328_27_gram586_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_27_gram600_run0 :=
  box30328_27_gram600_run0_eq

def box30328_27_gram600 : Tree 12 := .close 3 0x607550626570
private theorem box30328_27_gram600_checked : box30328_27_gram600.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram586_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram600_run (by decide +kernel)

def box30328_27_gram586 : Tree 12 := .split 0 0x0 5 7 (-90521301504966) box30328_27_gram587 box30328_27_gram600
theorem box30328_27_gram586_checked : box30328_27_gram586.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram585_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram586_run box30328_27_gram586_left_eq box30328_27_gram586_right_eq box30328_27_gram587_checked box30328_27_gram600_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
