module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram585_run : box27686_11_gram584_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram584_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram584_left

private def box27686_11_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram584_left 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram585_left : Option (Grid 12) := box27686_11_gram585_leftRows.map Grid.ofRows
private theorem box27686_11_gram585_left_eq : splitChild? row27686Orientation.signs box27686_11_gram584_left 0 0 1 10 (66143816184664) false = box27686_11_gram585_left := by decide +kernel

private def box27686_11_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram584_left 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram585_right : Option (Grid 12) := box27686_11_gram585_rightRows.map Grid.ofRows
private theorem box27686_11_gram585_right_eq : splitChild? row27686Orientation.signs box27686_11_gram584_left 0 0 1 10 (66143816184664) true = box27686_11_gram585_right := by decide +kernel

private theorem box27686_11_gram586_run : box27686_11_gram585_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram585_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram585_left

private def box27686_11_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram585_left 0 0 3 7 (85926422635378) false).map Grid.toRows)
private def box27686_11_gram586_left : Option (Grid 12) := box27686_11_gram586_leftRows.map Grid.ofRows
private theorem box27686_11_gram586_left_eq : splitChild? row27686Orientation.signs box27686_11_gram585_left 0 0 3 7 (85926422635378) false = box27686_11_gram586_left := by decide +kernel

private def box27686_11_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram585_left 0 0 3 7 (85926422635378) true).map Grid.toRows)
private def box27686_11_gram586_right : Option (Grid 12) := box27686_11_gram586_rightRows.map Grid.ofRows
private theorem box27686_11_gram586_right_eq : splitChild? row27686Orientation.signs box27686_11_gram585_left 0 0 3 7 (85926422635378) true = box27686_11_gram586_right := by decide +kernel

private theorem box27686_11_gram587_run : box27686_11_gram586_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram586_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram586_left

private def box27686_11_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram586_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram587_left : Option (Grid 12) := box27686_11_gram587_leftRows.map Grid.ofRows
private theorem box27686_11_gram587_left_eq : splitChild? row27686Orientation.signs box27686_11_gram586_left 0 0 1 7 (-89453929917239) false = box27686_11_gram587_left := by decide +kernel

private def box27686_11_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram586_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram587_right : Option (Grid 12) := box27686_11_gram587_rightRows.map Grid.ofRows
private theorem box27686_11_gram587_right_eq : splitChild? row27686Orientation.signs box27686_11_gram586_left 0 0 1 7 (-89453929917239) true = box27686_11_gram587_right := by decide +kernel

private def box27686_11_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram587_left.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_11_gram588_run0 : Option (Grid 12) := box27686_11_gram588_run0Rows.map Grid.ofRows
private theorem box27686_11_gram588_run0_eq : (box27686_11_gram587_left.bind (run row27686Orientation.signs 1 0x8731)) = box27686_11_gram588_run0 := by decide +kernel

private theorem box27686_11_gram588_run : box27686_11_gram587_left.bind (run row27686Orientation.signs 1 0x8731) = box27686_11_gram588_run0 :=
  box27686_11_gram588_run0_eq

private def box27686_11_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram588_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram588_left : Option (Grid 12) := box27686_11_gram588_leftRows.map Grid.ofRows
private theorem box27686_11_gram588_left_eq : splitChild? row27686Orientation.signs box27686_11_gram588_run0 0 0 1 10 (42833702452090) false = box27686_11_gram588_left := by decide +kernel

private def box27686_11_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram588_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram588_right : Option (Grid 12) := box27686_11_gram588_rightRows.map Grid.ofRows
private theorem box27686_11_gram588_right_eq : splitChild? row27686Orientation.signs box27686_11_gram588_run0 0 0 1 10 (42833702452090) true = box27686_11_gram588_right := by decide +kernel

private def box27686_11_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram588_left.bind (run row27686Orientation.signs 4 0x71a881a7718387a1))).map Grid.toRows)
private def box27686_11_gram589_run0 : Option (Grid 12) := box27686_11_gram589_run0Rows.map Grid.ofRows
private theorem box27686_11_gram589_run0_eq : (box27686_11_gram588_left.bind (run row27686Orientation.signs 4 0x71a881a7718387a1)) = box27686_11_gram589_run0 := by decide +kernel

private theorem box27686_11_gram589_run : box27686_11_gram588_left.bind (run row27686Orientation.signs 4 0x71a881a7718387a1) = box27686_11_gram589_run0 :=
  box27686_11_gram589_run0_eq

def box27686_11_gram589 : Tree 12 := .close 4 0x71a881a7718387a1
private theorem box27686_11_gram589_checked : box27686_11_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram588_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram589_run (by decide +kernel)

private def box27686_11_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram588_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471))).map Grid.toRows)
private def box27686_11_gram590_run0 : Option (Grid 12) := box27686_11_gram590_run0Rows.map Grid.ofRows
private theorem box27686_11_gram590_run0_eq : (box27686_11_gram588_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471)) = box27686_11_gram590_run0 := by decide +kernel

private theorem box27686_11_gram590_run : box27686_11_gram588_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471) = box27686_11_gram590_run0 :=
  box27686_11_gram590_run0_eq

private def box27686_11_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram590_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram590_left : Option (Grid 12) := box27686_11_gram590_leftRows.map Grid.ofRows
private theorem box27686_11_gram590_left_eq : splitChild? row27686Orientation.signs box27686_11_gram590_run0 0 0 3 7 (73918615040905) false = box27686_11_gram590_left := by decide +kernel

private def box27686_11_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram590_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram590_right : Option (Grid 12) := box27686_11_gram590_rightRows.map Grid.ofRows
private theorem box27686_11_gram590_right_eq : splitChild? row27686Orientation.signs box27686_11_gram590_run0 0 0 3 7 (73918615040905) true = box27686_11_gram590_right := by decide +kernel

private def box27686_11_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram590_left.bind (run row27686Orientation.signs 4 0x9830917380737031))).map Grid.toRows)
private def box27686_11_gram591_run0 : Option (Grid 12) := box27686_11_gram591_run0Rows.map Grid.ofRows
private theorem box27686_11_gram591_run0_eq : (box27686_11_gram590_left.bind (run row27686Orientation.signs 4 0x9830917380737031)) = box27686_11_gram591_run0 := by decide +kernel

private theorem box27686_11_gram591_run : box27686_11_gram590_left.bind (run row27686Orientation.signs 4 0x9830917380737031) = box27686_11_gram591_run0 :=
  box27686_11_gram591_run0_eq

private def box27686_11_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram591_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram591_left : Option (Grid 12) := box27686_11_gram591_leftRows.map Grid.ofRows
private theorem box27686_11_gram591_left_eq : splitChild? row27686Orientation.signs box27686_11_gram591_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram591_left := by decide +kernel

private def box27686_11_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram591_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram591_right : Option (Grid 12) := box27686_11_gram591_rightRows.map Grid.ofRows
private theorem box27686_11_gram591_right_eq : splitChild? row27686Orientation.signs box27686_11_gram591_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram591_right := by decide +kernel

private def box27686_11_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram591_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731))).map Grid.toRows)
private def box27686_11_gram592_run0 : Option (Grid 12) := box27686_11_gram592_run0Rows.map Grid.ofRows
private theorem box27686_11_gram592_run0_eq : (box27686_11_gram591_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731)) = box27686_11_gram592_run0 := by decide +kernel

private theorem box27686_11_gram592_run : box27686_11_gram591_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731) = box27686_11_gram592_run0 :=
  box27686_11_gram592_run0_eq

def box27686_11_gram592 : Tree 12 := .close 5 0x71a881a787a3a3718731
private theorem box27686_11_gram592_checked : box27686_11_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram591_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram592_run (by decide +kernel)

private def box27686_11_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram591_right.bind (run row27686Orientation.signs 10 0x409884a790878493807387a1a471437197417031))).map Grid.toRows)
private def box27686_11_gram593_run0 : Option (Grid 12) := box27686_11_gram593_run0Rows.map Grid.ofRows
private theorem box27686_11_gram593_run0_eq : (box27686_11_gram591_right.bind (run row27686Orientation.signs 10 0x409884a790878493807387a1a471437197417031)) = box27686_11_gram593_run0 := by decide +kernel

private theorem box27686_11_gram593_run : box27686_11_gram591_right.bind (run row27686Orientation.signs 10 0x409884a790878493807387a1a471437197417031) = box27686_11_gram593_run0 :=
  box27686_11_gram593_run0_eq

def box27686_11_gram593 : Tree 12 := .close 10 0x409884a790878493807387a1a471437197417031
private theorem box27686_11_gram593_checked : box27686_11_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram591_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram593_run (by decide +kernel)

def box27686_11_gram591 : Tree 12 := .split 4 0x9830917380737031 1 7 (-101108986783526) box27686_11_gram592 box27686_11_gram593
private theorem box27686_11_gram591_checked : box27686_11_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram590_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram591_run box27686_11_gram591_left_eq box27686_11_gram591_right_eq box27686_11_gram592_checked box27686_11_gram593_checked

private def box27686_11_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram590_right.bind (run row27686Orientation.signs 17 0xa84184a0849098308493a073a081a0518031983084a781a780735073437187317031))).map Grid.toRows)
private def box27686_11_gram594_run0 : Option (Grid 12) := box27686_11_gram594_run0Rows.map Grid.ofRows
private theorem box27686_11_gram594_run0_eq : (box27686_11_gram590_right.bind (run row27686Orientation.signs 17 0xa84184a0849098308493a073a081a0518031983084a781a780735073437187317031)) = box27686_11_gram594_run0 := by decide +kernel

private theorem box27686_11_gram594_run : box27686_11_gram590_right.bind (run row27686Orientation.signs 17 0xa84184a0849098308493a073a081a0518031983084a781a780735073437187317031) = box27686_11_gram594_run0 :=
  box27686_11_gram594_run0_eq

def box27686_11_gram594 : Tree 12 := .close 17 0xa84184a0849098308493a073a081a0518031983084a781a780735073437187317031
private theorem box27686_11_gram594_checked : box27686_11_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram594_run (by decide +kernel)

def box27686_11_gram590 : Tree 12 := .split 5 0xa341435175a154a1a471 3 7 (73918615040905) box27686_11_gram591 box27686_11_gram594
private theorem box27686_11_gram590_checked : box27686_11_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram590_run box27686_11_gram590_left_eq box27686_11_gram590_right_eq box27686_11_gram591_checked box27686_11_gram594_checked

def box27686_11_gram588 : Tree 12 := .split 1 0x8731 1 10 (42833702452090) box27686_11_gram589 box27686_11_gram590
private theorem box27686_11_gram588_checked : box27686_11_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram587_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram588_run box27686_11_gram588_left_eq box27686_11_gram588_right_eq box27686_11_gram589_checked box27686_11_gram590_checked

private def box27686_11_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram587_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram595_run0 : Option (Grid 12) := box27686_11_gram595_run0Rows.map Grid.ofRows
private theorem box27686_11_gram595_run0_eq : (box27686_11_gram587_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram595_run0 := by decide +kernel

private theorem box27686_11_gram595_run : box27686_11_gram587_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram595_run0 :=
  box27686_11_gram595_run0_eq

private def box27686_11_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram595_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram595_left : Option (Grid 12) := box27686_11_gram595_leftRows.map Grid.ofRows
private theorem box27686_11_gram595_left_eq : splitChild? row27686Orientation.signs box27686_11_gram595_run0 0 0 1 10 (42833702452090) false = box27686_11_gram595_left := by decide +kernel

private def box27686_11_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram595_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram595_right : Option (Grid 12) := box27686_11_gram595_rightRows.map Grid.ofRows
private theorem box27686_11_gram595_right_eq : splitChild? row27686Orientation.signs box27686_11_gram595_run0 0 0 1 10 (42833702452090) true = box27686_11_gram595_right := by decide +kernel

private def box27686_11_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram595_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram596_run0 : Option (Grid 12) := box27686_11_gram596_run0Rows.map Grid.ofRows
private theorem box27686_11_gram596_run0_eq : (box27686_11_gram595_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_11_gram596_run0 := by decide +kernel

private theorem box27686_11_gram596_run : box27686_11_gram595_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_11_gram596_run0 :=
  box27686_11_gram596_run0_eq

def box27686_11_gram596 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_11_gram596_checked : box27686_11_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram595_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram596_run (by decide +kernel)

private def box27686_11_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram595_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram597_run0 : Option (Grid 12) := box27686_11_gram597_run0Rows.map Grid.ofRows
private theorem box27686_11_gram597_run0_eq : (box27686_11_gram595_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_11_gram597_run0 := by decide +kernel

private theorem box27686_11_gram597_run : box27686_11_gram595_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_11_gram597_run0 :=
  box27686_11_gram597_run0_eq

def box27686_11_gram597 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_11_gram597_checked : box27686_11_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram595_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram597_run (by decide +kernel)

def box27686_11_gram595 : Tree 12 := .split 2 0x84717031 1 10 (42833702452090) box27686_11_gram596 box27686_11_gram597
private theorem box27686_11_gram595_checked : box27686_11_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram587_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram595_run box27686_11_gram595_left_eq box27686_11_gram595_right_eq box27686_11_gram596_checked box27686_11_gram597_checked

def box27686_11_gram587 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram588 box27686_11_gram595
private theorem box27686_11_gram587_checked : box27686_11_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram586_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram587_run box27686_11_gram587_left_eq box27686_11_gram587_right_eq box27686_11_gram588_checked box27686_11_gram595_checked

private def box27686_11_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram586_right.bind (run row27686Orientation.signs 10 0xa273827321303210213032102130321021733271))).map Grid.toRows)
private def box27686_11_gram598_run0 : Option (Grid 12) := box27686_11_gram598_run0Rows.map Grid.ofRows
private theorem box27686_11_gram598_run0_eq : (box27686_11_gram586_right.bind (run row27686Orientation.signs 10 0xa273827321303210213032102130321021733271)) = box27686_11_gram598_run0 := by decide +kernel

private theorem box27686_11_gram598_run : box27686_11_gram586_right.bind (run row27686Orientation.signs 10 0xa273827321303210213032102130321021733271) = box27686_11_gram598_run0 :=
  box27686_11_gram598_run0_eq

private def box27686_11_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram598_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram598_left : Option (Grid 12) := box27686_11_gram598_leftRows.map Grid.ofRows
private theorem box27686_11_gram598_left_eq : splitChild? row27686Orientation.signs box27686_11_gram598_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram598_left := by decide +kernel

private def box27686_11_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram598_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram598_right : Option (Grid 12) := box27686_11_gram598_rightRows.map Grid.ofRows
private theorem box27686_11_gram598_right_eq : splitChild? row27686Orientation.signs box27686_11_gram598_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram598_right := by decide +kernel

private def box27686_11_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram598_left.bind (run row27686Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box27686_11_gram599_run0 : Option (Grid 12) := box27686_11_gram599_run0Rows.map Grid.ofRows
private theorem box27686_11_gram599_run0_eq : (box27686_11_gram598_left.bind (run row27686Orientation.signs 3 0xa18787a18731)) = box27686_11_gram599_run0 := by decide +kernel

private theorem box27686_11_gram599_run : box27686_11_gram598_left.bind (run row27686Orientation.signs 3 0xa18787a18731) = box27686_11_gram599_run0 :=
  box27686_11_gram599_run0_eq

def box27686_11_gram599 : Tree 12 := .close 3 0xa18787a18731
private theorem box27686_11_gram599_checked : box27686_11_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram599_run (by decide +kernel)

private def box27686_11_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram598_right.bind (run row27686Orientation.signs 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731))).map Grid.toRows)
private def box27686_11_gram600_run0 : Option (Grid 12) := box27686_11_gram600_run0Rows.map Grid.ofRows
private theorem box27686_11_gram600_run0_eq : (box27686_11_gram598_right.bind (run row27686Orientation.signs 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731)) = box27686_11_gram600_run0 := by decide +kernel

private theorem box27686_11_gram600_run : box27686_11_gram598_right.bind (run row27686Orientation.signs 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731) = box27686_11_gram600_run0 :=
  box27686_11_gram600_run0_eq

def box27686_11_gram600 : Tree 12 := .close 13 0x87418490984084a781a7807387a1872182a1a4718471a2718731
private theorem box27686_11_gram600_checked : box27686_11_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram598_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram600_run (by decide +kernel)

def box27686_11_gram598 : Tree 12 := .split 10 0xa273827321303210213032102130321021733271 1 7 (-89453929917239) box27686_11_gram599 box27686_11_gram600
private theorem box27686_11_gram598_checked : box27686_11_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram598_run box27686_11_gram598_left_eq box27686_11_gram598_right_eq box27686_11_gram599_checked box27686_11_gram600_checked

def box27686_11_gram586 : Tree 12 := .split 0 0x0 3 7 (85926422635378) box27686_11_gram587 box27686_11_gram598
private theorem box27686_11_gram586_checked : box27686_11_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram585_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram586_run box27686_11_gram586_left_eq box27686_11_gram586_right_eq box27686_11_gram587_checked box27686_11_gram598_checked

private theorem box27686_11_gram601_run : box27686_11_gram585_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram585_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram585_right

private def box27686_11_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram585_right 0 0 3 7 (85926422635378) false).map Grid.toRows)
private def box27686_11_gram601_left : Option (Grid 12) := box27686_11_gram601_leftRows.map Grid.ofRows
private theorem box27686_11_gram601_left_eq : splitChild? row27686Orientation.signs box27686_11_gram585_right 0 0 3 7 (85926422635378) false = box27686_11_gram601_left := by decide +kernel

private def box27686_11_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram585_right 0 0 3 7 (85926422635378) true).map Grid.toRows)
private def box27686_11_gram601_right : Option (Grid 12) := box27686_11_gram601_rightRows.map Grid.ofRows
private theorem box27686_11_gram601_right_eq : splitChild? row27686Orientation.signs box27686_11_gram585_right 0 0 3 7 (85926422635378) true = box27686_11_gram601_right := by decide +kernel

private theorem box27686_11_gram602_run : box27686_11_gram601_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram601_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram601_left

private def box27686_11_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram601_left 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram602_left : Option (Grid 12) := box27686_11_gram602_leftRows.map Grid.ofRows
private theorem box27686_11_gram602_left_eq : splitChild? row27686Orientation.signs box27686_11_gram601_left 0 0 1 10 (89453929917238) false = box27686_11_gram602_left := by decide +kernel

private def box27686_11_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram601_left 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram602_right : Option (Grid 12) := box27686_11_gram602_rightRows.map Grid.ofRows
private theorem box27686_11_gram602_right_eq : splitChild? row27686Orientation.signs box27686_11_gram601_left 0 0 1 10 (89453929917238) true = box27686_11_gram602_right := by decide +kernel

private theorem box27686_11_gram603_run : box27686_11_gram602_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram602_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram602_left

private def box27686_11_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram602_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram603_left : Option (Grid 12) := box27686_11_gram603_leftRows.map Grid.ofRows
private theorem box27686_11_gram603_left_eq : splitChild? row27686Orientation.signs box27686_11_gram602_left 0 0 1 7 (-89453929917239) false = box27686_11_gram603_left := by decide +kernel

private def box27686_11_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram602_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram603_right : Option (Grid 12) := box27686_11_gram603_rightRows.map Grid.ofRows
private theorem box27686_11_gram603_right_eq : splitChild? row27686Orientation.signs box27686_11_gram602_left 0 0 1 7 (-89453929917239) true = box27686_11_gram603_right := by decide +kernel

private def box27686_11_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram603_left.bind (run row27686Orientation.signs 9 0xa3414351a051507375a154a1a47197317031))).map Grid.toRows)
private def box27686_11_gram604_run0 : Option (Grid 12) := box27686_11_gram604_run0Rows.map Grid.ofRows
private theorem box27686_11_gram604_run0_eq : (box27686_11_gram603_left.bind (run row27686Orientation.signs 9 0xa3414351a051507375a154a1a47197317031)) = box27686_11_gram604_run0 := by decide +kernel

private theorem box27686_11_gram604_run : box27686_11_gram603_left.bind (run row27686Orientation.signs 9 0xa3414351a051507375a154a1a47197317031) = box27686_11_gram604_run0 :=
  box27686_11_gram604_run0_eq

private def box27686_11_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram604_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram604_left : Option (Grid 12) := box27686_11_gram604_leftRows.map Grid.ofRows
private theorem box27686_11_gram604_left_eq : splitChild? row27686Orientation.signs box27686_11_gram604_run0 0 0 3 7 (73918615040905) false = box27686_11_gram604_left := by decide +kernel

private def box27686_11_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram604_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram604_right : Option (Grid 12) := box27686_11_gram604_rightRows.map Grid.ofRows
private theorem box27686_11_gram604_right_eq : splitChild? row27686Orientation.signs box27686_11_gram604_run0 0 0 3 7 (73918615040905) true = box27686_11_gram604_right := by decide +kernel

private def box27686_11_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram604_left.bind (run row27686Orientation.signs 20 0x987387a1984184a09740983084a787a38493a0738073a3414031983087a391738073a37143717031))).map Grid.toRows)
private def box27686_11_gram605_run0 : Option (Grid 12) := box27686_11_gram605_run0Rows.map Grid.ofRows
private theorem box27686_11_gram605_run0_eq : (box27686_11_gram604_left.bind (run row27686Orientation.signs 20 0x987387a1984184a09740983084a787a38493a0738073a3414031983087a391738073a37143717031)) = box27686_11_gram605_run0 := by decide +kernel

private theorem box27686_11_gram605_run : box27686_11_gram604_left.bind (run row27686Orientation.signs 20 0x987387a1984184a09740983084a787a38493a0738073a3414031983087a391738073a37143717031) = box27686_11_gram605_run0 :=
  box27686_11_gram605_run0_eq

def box27686_11_gram605 : Tree 12 := .close 20 0x987387a1984184a09740983084a787a38493a0738073a3414031983087a391738073a37143717031
private theorem box27686_11_gram605_checked : box27686_11_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram604_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram605_run (by decide +kernel)

private def box27686_11_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram604_right.bind (run row27686Orientation.signs 15 0x409884a784939083807387a1403187a09830a0738073a371437187317031))).map Grid.toRows)
private def box27686_11_gram606_run0 : Option (Grid 12) := box27686_11_gram606_run0Rows.map Grid.ofRows
private theorem box27686_11_gram606_run0_eq : (box27686_11_gram604_right.bind (run row27686Orientation.signs 15 0x409884a784939083807387a1403187a09830a0738073a371437187317031)) = box27686_11_gram606_run0 := by decide +kernel

private theorem box27686_11_gram606_run : box27686_11_gram604_right.bind (run row27686Orientation.signs 15 0x409884a784939083807387a1403187a09830a0738073a371437187317031) = box27686_11_gram606_run0 :=
  box27686_11_gram606_run0_eq

def box27686_11_gram606 : Tree 12 := .close 15 0x409884a784939083807387a1403187a09830a0738073a371437187317031
private theorem box27686_11_gram606_checked : box27686_11_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram604_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram606_run (by decide +kernel)

def box27686_11_gram604 : Tree 12 := .split 9 0xa3414351a051507375a154a1a47197317031 3 7 (73918615040905) box27686_11_gram605 box27686_11_gram606
private theorem box27686_11_gram604_checked : box27686_11_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram603_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram604_run box27686_11_gram604_left_eq box27686_11_gram604_right_eq box27686_11_gram605_checked box27686_11_gram606_checked

private def box27686_11_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram603_right.bind (run row27686Orientation.signs 14 0x81748490984084a7807387a187a3a34184934371435154a1a4717031))).map Grid.toRows)
private def box27686_11_gram607_run0 : Option (Grid 12) := box27686_11_gram607_run0Rows.map Grid.ofRows
private theorem box27686_11_gram607_run0_eq : (box27686_11_gram603_right.bind (run row27686Orientation.signs 14 0x81748490984084a7807387a187a3a34184934371435154a1a4717031)) = box27686_11_gram607_run0 := by decide +kernel

private theorem box27686_11_gram607_run : box27686_11_gram603_right.bind (run row27686Orientation.signs 14 0x81748490984084a7807387a187a3a34184934371435154a1a4717031) = box27686_11_gram607_run0 :=
  box27686_11_gram607_run0_eq

def box27686_11_gram607 : Tree 12 := .close 14 0x81748490984084a7807387a187a3a34184934371435154a1a4717031
private theorem box27686_11_gram607_checked : box27686_11_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram603_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram607_run (by decide +kernel)

def box27686_11_gram603 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram604 box27686_11_gram607
private theorem box27686_11_gram603_checked : box27686_11_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram602_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram603_run box27686_11_gram603_left_eq box27686_11_gram603_right_eq box27686_11_gram604_checked box27686_11_gram607_checked

private def box27686_11_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram602_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_11_gram608_run0 : Option (Grid 12) := box27686_11_gram608_run0Rows.map Grid.ofRows
private theorem box27686_11_gram608_run0_eq : (box27686_11_gram602_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_11_gram608_run0 := by decide +kernel

private theorem box27686_11_gram608_run : box27686_11_gram602_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_11_gram608_run0 :=
  box27686_11_gram608_run0_eq

private def box27686_11_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram608_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram608_left : Option (Grid 12) := box27686_11_gram608_leftRows.map Grid.ofRows
private theorem box27686_11_gram608_left_eq : splitChild? row27686Orientation.signs box27686_11_gram608_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram608_left := by decide +kernel

private def box27686_11_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram608_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram608_right : Option (Grid 12) := box27686_11_gram608_rightRows.map Grid.ofRows
private theorem box27686_11_gram608_right_eq : splitChild? row27686Orientation.signs box27686_11_gram608_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram608_right := by decide +kernel

private def box27686_11_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram608_left.bind (run row27686Orientation.signs 10 0xa3414351a051a941507375a154a1a47187317031))).map Grid.toRows)
private def box27686_11_gram609_run0 : Option (Grid 12) := box27686_11_gram609_run0Rows.map Grid.ofRows
private theorem box27686_11_gram609_run0_eq : (box27686_11_gram608_left.bind (run row27686Orientation.signs 10 0xa3414351a051a941507375a154a1a47187317031)) = box27686_11_gram609_run0 := by decide +kernel

private theorem box27686_11_gram609_run : box27686_11_gram608_left.bind (run row27686Orientation.signs 10 0xa3414351a051a941507375a154a1a47187317031) = box27686_11_gram609_run0 :=
  box27686_11_gram609_run0_eq

private def box27686_11_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram609_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram609_left : Option (Grid 12) := box27686_11_gram609_leftRows.map Grid.ofRows
private theorem box27686_11_gram609_left_eq : splitChild? row27686Orientation.signs box27686_11_gram609_run0 0 0 3 7 (73918615040905) false = box27686_11_gram609_left := by decide +kernel

private def box27686_11_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram609_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram609_right : Option (Grid 12) := box27686_11_gram609_rightRows.map Grid.ofRows
private theorem box27686_11_gram609_right_eq : splitChild? row27686Orientation.signs box27686_11_gram609_run0 0 0 3 7 (73918615040905) true = box27686_11_gram609_right := by decide +kernel

private def box27686_11_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram609_left.bind (run row27686Orientation.signs 30 0x807387a187a080a4a0848493807398a087a084a0a490a983807387a0984084a78493807387a0a9409830a0738073a341403187a0a073807343717031))).map Grid.toRows)
private def box27686_11_gram610_run0 : Option (Grid 12) := box27686_11_gram610_run0Rows.map Grid.ofRows
private theorem box27686_11_gram610_run0_eq : (box27686_11_gram609_left.bind (run row27686Orientation.signs 30 0x807387a187a080a4a0848493807398a087a084a0a490a983807387a0984084a78493807387a0a9409830a0738073a341403187a0a073807343717031)) = box27686_11_gram610_run0 := by decide +kernel

private theorem box27686_11_gram610_run : box27686_11_gram609_left.bind (run row27686Orientation.signs 30 0x807387a187a080a4a0848493807398a087a084a0a490a983807387a0984084a78493807387a0a9409830a0738073a341403187a0a073807343717031) = box27686_11_gram610_run0 :=
  box27686_11_gram610_run0_eq

def box27686_11_gram610 : Tree 12 := .close 30 0x807387a187a080a4a0848493807398a087a084a0a490a983807387a0984084a78493807387a0a9409830a0738073a341403187a0a073807343717031
private theorem box27686_11_gram610_checked : box27686_11_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram609_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram610_run (by decide +kernel)

private def box27686_11_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram609_right.bind (run row27686Orientation.signs 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_11_gram611_run0 : Option (Grid 12) := box27686_11_gram611_run0Rows.map Grid.ofRows
private theorem box27686_11_gram611_run0_eq : (box27686_11_gram609_right.bind (run row27686Orientation.signs 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031)) = box27686_11_gram611_run0 := by decide +kernel

private theorem box27686_11_gram611_run : box27686_11_gram609_right.bind (run row27686Orientation.signs 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031) = box27686_11_gram611_run0 :=
  box27686_11_gram611_run0_eq

def box27686_11_gram611 : Tree 12 := .close 16 0x81748493817387a1984187a084a0984084a784939173a0738073437187317031
private theorem box27686_11_gram611_checked : box27686_11_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram609_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram611_run (by decide +kernel)

def box27686_11_gram609 : Tree 12 := .split 10 0xa3414351a051a941507375a154a1a47187317031 3 7 (73918615040905) box27686_11_gram610 box27686_11_gram611
private theorem box27686_11_gram609_checked : box27686_11_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram609_run box27686_11_gram609_left_eq box27686_11_gram609_right_eq box27686_11_gram610_checked box27686_11_gram611_checked

private def box27686_11_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram608_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_11_gram612_run0 : Option (Grid 12) := box27686_11_gram612_run0Rows.map Grid.ofRows
private theorem box27686_11_gram612_run0_eq : (box27686_11_gram608_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_11_gram612_run0 := by decide +kernel

private theorem box27686_11_gram612_run : box27686_11_gram608_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_11_gram612_run0 :=
  box27686_11_gram612_run0_eq

private def box27686_11_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram612_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram612_left : Option (Grid 12) := box27686_11_gram612_leftRows.map Grid.ofRows
private theorem box27686_11_gram612_left_eq : splitChild? row27686Orientation.signs box27686_11_gram612_run0 0 0 3 7 (73918615040905) false = box27686_11_gram612_left := by decide +kernel

private def box27686_11_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram612_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram612_right : Option (Grid 12) := box27686_11_gram612_rightRows.map Grid.ofRows
private theorem box27686_11_gram612_right_eq : splitChild? row27686Orientation.signs box27686_11_gram612_run0 0 0 3 7 (73918615040905) true = box27686_11_gram612_right := by decide +kernel

private def box27686_11_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram612_left.bind (run row27686Orientation.signs 20 0x71a881a771848174874184a0849098308430a073807387a1a051403187a384935073a37143717031))).map Grid.toRows)
private def box27686_11_gram613_run0 : Option (Grid 12) := box27686_11_gram613_run0Rows.map Grid.ofRows
private theorem box27686_11_gram613_run0_eq : (box27686_11_gram612_left.bind (run row27686Orientation.signs 20 0x71a881a771848174874184a0849098308430a073807387a1a051403187a384935073a37143717031)) = box27686_11_gram613_run0 := by decide +kernel

private theorem box27686_11_gram613_run : box27686_11_gram612_left.bind (run row27686Orientation.signs 20 0x71a881a771848174874184a0849098308430a073807387a1a051403187a384935073a37143717031) = box27686_11_gram613_run0 :=
  box27686_11_gram613_run0_eq

def box27686_11_gram613 : Tree 12 := .close 20 0x71a881a771848174874184a0849098308430a073807387a1a051403187a384935073a37143717031
private theorem box27686_11_gram613_checked : box27686_11_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram613_run (by decide +kernel)

private def box27686_11_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram612_right.bind (run row27686Orientation.signs 7 0x5073403187a38493a37143717031))).map Grid.toRows)
private def box27686_11_gram614_run0 : Option (Grid 12) := box27686_11_gram614_run0Rows.map Grid.ofRows
private theorem box27686_11_gram614_run0_eq : (box27686_11_gram612_right.bind (run row27686Orientation.signs 7 0x5073403187a38493a37143717031)) = box27686_11_gram614_run0 := by decide +kernel

private theorem box27686_11_gram614_run : box27686_11_gram612_right.bind (run row27686Orientation.signs 7 0x5073403187a38493a37143717031) = box27686_11_gram614_run0 :=
  box27686_11_gram614_run0_eq

private def box27686_11_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram614_run0 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram614_left : Option (Grid 12) := box27686_11_gram614_leftRows.map Grid.ofRows
private theorem box27686_11_gram614_left_eq : splitChild? row27686Orientation.signs box27686_11_gram614_run0 0 0 1 10 (101108986783525) false = box27686_11_gram614_left := by decide +kernel

private def box27686_11_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram614_run0 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram614_right : Option (Grid 12) := box27686_11_gram614_rightRows.map Grid.ofRows
private theorem box27686_11_gram614_right_eq : splitChild? row27686Orientation.signs box27686_11_gram614_run0 0 0 1 10 (101108986783525) true = box27686_11_gram614_right := by decide +kernel

private def box27686_11_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram614_left.bind (run row27686Orientation.signs 9 0x874184a0849098308173a073807387a1a471))).map Grid.toRows)
private def box27686_11_gram615_run0 : Option (Grid 12) := box27686_11_gram615_run0Rows.map Grid.ofRows
private theorem box27686_11_gram615_run0_eq : (box27686_11_gram614_left.bind (run row27686Orientation.signs 9 0x874184a0849098308173a073807387a1a471)) = box27686_11_gram615_run0 := by decide +kernel

private theorem box27686_11_gram615_run : box27686_11_gram614_left.bind (run row27686Orientation.signs 9 0x874184a0849098308173a073807387a1a471) = box27686_11_gram615_run0 :=
  box27686_11_gram615_run0_eq

def box27686_11_gram615 : Tree 12 := .close 9 0x874184a0849098308173a073807387a1a471
private theorem box27686_11_gram615_checked : box27686_11_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram614_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram615_run (by decide +kernel)

private def box27686_11_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram614_right.bind (run row27686Orientation.signs 11 0xa084a07384a084909830807387a187a3a471a051a341))).map Grid.toRows)
private def box27686_11_gram616_run0 : Option (Grid 12) := box27686_11_gram616_run0Rows.map Grid.ofRows
private theorem box27686_11_gram616_run0_eq : (box27686_11_gram614_right.bind (run row27686Orientation.signs 11 0xa084a07384a084909830807387a187a3a471a051a341)) = box27686_11_gram616_run0 := by decide +kernel

private theorem box27686_11_gram616_run : box27686_11_gram614_right.bind (run row27686Orientation.signs 11 0xa084a07384a084909830807387a187a3a471a051a341) = box27686_11_gram616_run0 :=
  box27686_11_gram616_run0_eq

def box27686_11_gram616 : Tree 12 := .close 11 0xa084a07384a084909830807387a187a3a471a051a341
private theorem box27686_11_gram616_checked : box27686_11_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram614_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram616_run (by decide +kernel)

def box27686_11_gram614 : Tree 12 := .split 7 0x5073403187a38493a37143717031 1 10 (101108986783525) box27686_11_gram615 box27686_11_gram616
private theorem box27686_11_gram614_checked : box27686_11_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram614_run box27686_11_gram614_left_eq box27686_11_gram614_right_eq box27686_11_gram615_checked box27686_11_gram616_checked

def box27686_11_gram612 : Tree 12 := .split 1 0x75a1 3 7 (73918615040905) box27686_11_gram613 box27686_11_gram614
private theorem box27686_11_gram612_checked : box27686_11_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram612_run box27686_11_gram612_left_eq box27686_11_gram612_right_eq box27686_11_gram613_checked box27686_11_gram614_checked

def box27686_11_gram608 : Tree 12 := .split 3 0x435154a1a471 1 7 (-89453929917239) box27686_11_gram609 box27686_11_gram612
private theorem box27686_11_gram608_checked : box27686_11_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram602_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram608_run box27686_11_gram608_left_eq box27686_11_gram608_right_eq box27686_11_gram609_checked box27686_11_gram612_checked

def box27686_11_gram602 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram603 box27686_11_gram608
private theorem box27686_11_gram602_checked : box27686_11_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram601_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram602_run box27686_11_gram602_left_eq box27686_11_gram602_right_eq box27686_11_gram603_checked box27686_11_gram608_checked

private def box27686_11_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram601_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_11_gram617_run0 : Option (Grid 12) := box27686_11_gram617_run0Rows.map Grid.ofRows
private theorem box27686_11_gram617_run0_eq : (box27686_11_gram601_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_11_gram617_run0 := by decide +kernel

private theorem box27686_11_gram617_run : box27686_11_gram601_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_11_gram617_run0 :=
  box27686_11_gram617_run0_eq

private def box27686_11_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram617_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram617_left : Option (Grid 12) := box27686_11_gram617_leftRows.map Grid.ofRows
private theorem box27686_11_gram617_left_eq : splitChild? row27686Orientation.signs box27686_11_gram617_run0 0 0 1 10 (89453929917238) false = box27686_11_gram617_left := by decide +kernel

private def box27686_11_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram617_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram617_right : Option (Grid 12) := box27686_11_gram617_rightRows.map Grid.ofRows
private theorem box27686_11_gram617_right_eq : splitChild? row27686Orientation.signs box27686_11_gram617_run0 0 0 1 10 (89453929917238) true = box27686_11_gram617_right := by decide +kernel

private theorem box27686_11_gram618_run : box27686_11_gram617_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram617_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram617_left

private def box27686_11_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram617_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram618_left : Option (Grid 12) := box27686_11_gram618_leftRows.map Grid.ofRows
private theorem box27686_11_gram618_left_eq : splitChild? row27686Orientation.signs box27686_11_gram617_left 0 0 1 7 (-89453929917239) false = box27686_11_gram618_left := by decide +kernel

private def box27686_11_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram617_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram618_right : Option (Grid 12) := box27686_11_gram618_rightRows.map Grid.ofRows
private theorem box27686_11_gram618_right_eq : splitChild? row27686Orientation.signs box27686_11_gram617_left 0 0 1 7 (-89453929917239) true = box27686_11_gram618_right := by decide +kernel

private def box27686_11_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram618_left.bind (run row27686Orientation.signs 6 0x87a5857387a175a187317531))).map Grid.toRows)
private def box27686_11_gram619_run0 : Option (Grid 12) := box27686_11_gram619_run0Rows.map Grid.ofRows
private theorem box27686_11_gram619_run0_eq : (box27686_11_gram618_left.bind (run row27686Orientation.signs 6 0x87a5857387a175a187317531)) = box27686_11_gram619_run0 := by decide +kernel

private theorem box27686_11_gram619_run : box27686_11_gram618_left.bind (run row27686Orientation.signs 6 0x87a5857387a175a187317531) = box27686_11_gram619_run0 :=
  box27686_11_gram619_run0_eq

def box27686_11_gram619 : Tree 12 := .close 6 0x87a5857387a175a187317531
private theorem box27686_11_gram619_checked : box27686_11_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram619_run (by decide +kernel)

private def box27686_11_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram618_right.bind (run row27686Orientation.signs 18 0x984084934031984084934351a051a941983084a78073507375a154a1a471437187317031))).map Grid.toRows)
private def box27686_11_gram620_run0 : Option (Grid 12) := box27686_11_gram620_run0Rows.map Grid.ofRows
private theorem box27686_11_gram620_run0_eq : (box27686_11_gram618_right.bind (run row27686Orientation.signs 18 0x984084934031984084934351a051a941983084a78073507375a154a1a471437187317031)) = box27686_11_gram620_run0 := by decide +kernel

private theorem box27686_11_gram620_run : box27686_11_gram618_right.bind (run row27686Orientation.signs 18 0x984084934031984084934351a051a941983084a78073507375a154a1a471437187317031) = box27686_11_gram620_run0 :=
  box27686_11_gram620_run0_eq

private def box27686_11_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram620_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram620_left : Option (Grid 12) := box27686_11_gram620_leftRows.map Grid.ofRows
private theorem box27686_11_gram620_left_eq : splitChild? row27686Orientation.signs box27686_11_gram620_run0 0 0 3 7 (97934230229851) false = box27686_11_gram620_left := by decide +kernel

private def box27686_11_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram620_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram620_right : Option (Grid 12) := box27686_11_gram620_rightRows.map Grid.ofRows
private theorem box27686_11_gram620_right_eq : splitChild? row27686Orientation.signs box27686_11_gram620_run0 0 0 3 7 (97934230229851) true = box27686_11_gram620_right := by decide +kernel

private def box27686_11_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram620_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_11_gram621_run0 : Option (Grid 12) := box27686_11_gram621_run0Rows.map Grid.ofRows
private theorem box27686_11_gram621_run0_eq : (box27686_11_gram620_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031)) = box27686_11_gram621_run0 := by decide +kernel

private theorem box27686_11_gram621_run : box27686_11_gram620_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031) = box27686_11_gram621_run0 :=
  box27686_11_gram621_run0_eq

def box27686_11_gram621 : Tree 12 := .close 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031
private theorem box27686_11_gram621_checked : box27686_11_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram621_run (by decide +kernel)

private def box27686_11_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram620_right.bind (run row27686Orientation.signs 11 0x8174817387a187a084a084909840a0738073a3717031))).map Grid.toRows)
private def box27686_11_gram622_run0 : Option (Grid 12) := box27686_11_gram622_run0Rows.map Grid.ofRows
private theorem box27686_11_gram622_run0_eq : (box27686_11_gram620_right.bind (run row27686Orientation.signs 11 0x8174817387a187a084a084909840a0738073a3717031)) = box27686_11_gram622_run0 := by decide +kernel

private theorem box27686_11_gram622_run : box27686_11_gram620_right.bind (run row27686Orientation.signs 11 0x8174817387a187a084a084909840a0738073a3717031) = box27686_11_gram622_run0 :=
  box27686_11_gram622_run0_eq

def box27686_11_gram622 : Tree 12 := .close 11 0x8174817387a187a084a084909840a0738073a3717031
private theorem box27686_11_gram622_checked : box27686_11_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram620_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram622_run (by decide +kernel)

def box27686_11_gram620 : Tree 12 := .split 18 0x984084934031984084934351a051a941983084a78073507375a154a1a471437187317031 3 7 (97934230229851) box27686_11_gram621 box27686_11_gram622
private theorem box27686_11_gram620_checked : box27686_11_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram618_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram620_run box27686_11_gram620_left_eq box27686_11_gram620_right_eq box27686_11_gram621_checked box27686_11_gram622_checked

def box27686_11_gram618 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram619 box27686_11_gram620
private theorem box27686_11_gram618_checked : box27686_11_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram617_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram618_run box27686_11_gram618_left_eq box27686_11_gram618_right_eq box27686_11_gram619_checked box27686_11_gram620_checked

private def box27686_11_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram617_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_11_gram623_run0 : Option (Grid 12) := box27686_11_gram623_run0Rows.map Grid.ofRows
private theorem box27686_11_gram623_run0_eq : (box27686_11_gram617_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_11_gram623_run0 := by decide +kernel

private theorem box27686_11_gram623_run : box27686_11_gram617_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_11_gram623_run0 :=
  box27686_11_gram623_run0_eq

private def box27686_11_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram623_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram623_left : Option (Grid 12) := box27686_11_gram623_leftRows.map Grid.ofRows
private theorem box27686_11_gram623_left_eq : splitChild? row27686Orientation.signs box27686_11_gram623_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram623_left := by decide +kernel

private def box27686_11_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram623_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram623_right : Option (Grid 12) := box27686_11_gram623_rightRows.map Grid.ofRows
private theorem box27686_11_gram623_right_eq : splitChild? row27686Orientation.signs box27686_11_gram623_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram623_right := by decide +kernel

private def box27686_11_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram623_left.bind (run row27686Orientation.signs 20 0x81748493817387a1435187a084a0984084a771a58493a073807354a1a471a3714371873175317031))).map Grid.toRows)
private def box27686_11_gram624_run0 : Option (Grid 12) := box27686_11_gram624_run0Rows.map Grid.ofRows
private theorem box27686_11_gram624_run0_eq : (box27686_11_gram623_left.bind (run row27686Orientation.signs 20 0x81748493817387a1435187a084a0984084a771a58493a073807354a1a471a3714371873175317031)) = box27686_11_gram624_run0 := by decide +kernel

private theorem box27686_11_gram624_run : box27686_11_gram623_left.bind (run row27686Orientation.signs 20 0x81748493817387a1435187a084a0984084a771a58493a073807354a1a471a3714371873175317031) = box27686_11_gram624_run0 :=
  box27686_11_gram624_run0_eq

def box27686_11_gram624 : Tree 12 := .close 20 0x81748493817387a1435187a084a0984084a771a58493a073807354a1a471a3714371873175317031
private theorem box27686_11_gram624_checked : box27686_11_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram624_run (by decide +kernel)

private def box27686_11_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram623_right.bind (run row27686Orientation.signs 15 0xa05140319840849350734351a941983084a7807354a1a471437187317031))).map Grid.toRows)
private def box27686_11_gram625_run0 : Option (Grid 12) := box27686_11_gram625_run0Rows.map Grid.ofRows
private theorem box27686_11_gram625_run0_eq : (box27686_11_gram623_right.bind (run row27686Orientation.signs 15 0xa05140319840849350734351a941983084a7807354a1a471437187317031)) = box27686_11_gram625_run0 := by decide +kernel

private theorem box27686_11_gram625_run : box27686_11_gram623_right.bind (run row27686Orientation.signs 15 0xa05140319840849350734351a941983084a7807354a1a471437187317031) = box27686_11_gram625_run0 :=
  box27686_11_gram625_run0_eq

private def box27686_11_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram625_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram625_left : Option (Grid 12) := box27686_11_gram625_leftRows.map Grid.ofRows
private theorem box27686_11_gram625_left_eq : splitChild? row27686Orientation.signs box27686_11_gram625_run0 0 0 3 7 (97934230229851) false = box27686_11_gram625_left := by decide +kernel

private def box27686_11_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram625_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram625_right : Option (Grid 12) := box27686_11_gram625_rightRows.map Grid.ofRows
private theorem box27686_11_gram625_right_eq : splitChild? row27686Orientation.signs box27686_11_gram625_run0 0 0 3 7 (97934230229851) true = box27686_11_gram625_right := by decide +kernel

private def box27686_11_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram625_left.bind (run row27686Orientation.signs 11 0x849398a0a9409840a9839173a0738073a37143717031))).map Grid.toRows)
private def box27686_11_gram626_run0 : Option (Grid 12) := box27686_11_gram626_run0Rows.map Grid.ofRows
private theorem box27686_11_gram626_run0_eq : (box27686_11_gram625_left.bind (run row27686Orientation.signs 11 0x849398a0a9409840a9839173a0738073a37143717031)) = box27686_11_gram626_run0 := by decide +kernel

private theorem box27686_11_gram626_run : box27686_11_gram625_left.bind (run row27686Orientation.signs 11 0x849398a0a9409840a9839173a0738073a37143717031) = box27686_11_gram626_run0 :=
  box27686_11_gram626_run0_eq

private def box27686_11_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram626_run0 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram626_left : Option (Grid 12) := box27686_11_gram626_leftRows.map Grid.ofRows
private theorem box27686_11_gram626_left_eq : splitChild? row27686Orientation.signs box27686_11_gram626_run0 0 0 1 10 (101108986783525) false = box27686_11_gram626_left := by decide +kernel

private def box27686_11_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram626_run0 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram626_right : Option (Grid 12) := box27686_11_gram626_rightRows.map Grid.ofRows
private theorem box27686_11_gram626_right_eq : splitChild? row27686Orientation.signs box27686_11_gram626_run0 0 0 1 10 (101108986783525) true = box27686_11_gram626_right := by decide +kernel

private def box27686_11_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram626_left.bind (run row27686Orientation.signs 17 0x9174978391838173984387a184a1435198a084a0a94087a3a983a07354a1a471a371))).map Grid.toRows)
private def box27686_11_gram627_run0 : Option (Grid 12) := box27686_11_gram627_run0Rows.map Grid.ofRows
private theorem box27686_11_gram627_run0_eq : (box27686_11_gram626_left.bind (run row27686Orientation.signs 17 0x9174978391838173984387a184a1435198a084a0a94087a3a983a07354a1a471a371)) = box27686_11_gram627_run0 := by decide +kernel

private theorem box27686_11_gram627_run : box27686_11_gram626_left.bind (run row27686Orientation.signs 17 0x9174978391838173984387a184a1435198a084a0a94087a3a983a07354a1a471a371) = box27686_11_gram627_run0 :=
  box27686_11_gram627_run0_eq

def box27686_11_gram627 : Tree 12 := .close 17 0x9174978391838173984387a184a1435198a084a0a94087a3a983a07354a1a471a371
private theorem box27686_11_gram627_checked : box27686_11_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram627_run (by decide +kernel)

private def box27686_11_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram626_right.bind (run row27686Orientation.signs 15 0x917497839183817387a187a09840804384a1a48184a0a073a471a371a051))).map Grid.toRows)
private def box27686_11_gram628_run0 : Option (Grid 12) := box27686_11_gram628_run0Rows.map Grid.ofRows
private theorem box27686_11_gram628_run0_eq : (box27686_11_gram626_right.bind (run row27686Orientation.signs 15 0x917497839183817387a187a09840804384a1a48184a0a073a471a371a051)) = box27686_11_gram628_run0 := by decide +kernel

private theorem box27686_11_gram628_run : box27686_11_gram626_right.bind (run row27686Orientation.signs 15 0x917497839183817387a187a09840804384a1a48184a0a073a471a371a051) = box27686_11_gram628_run0 :=
  box27686_11_gram628_run0_eq

def box27686_11_gram628 : Tree 12 := .close 15 0x917497839183817387a187a09840804384a1a48184a0a073a471a371a051
private theorem box27686_11_gram628_checked : box27686_11_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram628_run (by decide +kernel)

def box27686_11_gram626 : Tree 12 := .split 11 0x849398a0a9409840a9839173a0738073a37143717031 1 10 (101108986783525) box27686_11_gram627 box27686_11_gram628
private theorem box27686_11_gram626_checked : box27686_11_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram626_run box27686_11_gram626_left_eq box27686_11_gram626_right_eq box27686_11_gram627_checked box27686_11_gram628_checked

private def box27686_11_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram625_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098409173a0738073a3717031))).map Grid.toRows)
private def box27686_11_gram629_run0 : Option (Grid 12) := box27686_11_gram629_run0Rows.map Grid.ofRows
private theorem box27686_11_gram629_run0_eq : (box27686_11_gram625_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098409173a0738073a3717031)) = box27686_11_gram629_run0 := by decide +kernel

private theorem box27686_11_gram629_run : box27686_11_gram625_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098409173a0738073a3717031) = box27686_11_gram629_run0 :=
  box27686_11_gram629_run0_eq

def box27686_11_gram629 : Tree 12 := .close 14 0x917497839183817387a198a087a0a94098409173a0738073a3717031
private theorem box27686_11_gram629_checked : box27686_11_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram625_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram629_run (by decide +kernel)

def box27686_11_gram625 : Tree 12 := .split 15 0xa05140319840849350734351a941983084a7807354a1a471437187317031 3 7 (97934230229851) box27686_11_gram626 box27686_11_gram629
private theorem box27686_11_gram625_checked : box27686_11_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram623_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram625_run box27686_11_gram625_left_eq box27686_11_gram625_right_eq box27686_11_gram626_checked box27686_11_gram629_checked

def box27686_11_gram623 : Tree 12 := .split 3 0xa051507375a1 1 7 (-89453929917239) box27686_11_gram624 box27686_11_gram625
private theorem box27686_11_gram623_checked : box27686_11_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram617_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram623_run box27686_11_gram623_left_eq box27686_11_gram623_right_eq box27686_11_gram624_checked box27686_11_gram625_checked

def box27686_11_gram617 : Tree 12 := .split 1 0x7031 1 10 (89453929917238) box27686_11_gram618 box27686_11_gram623
private theorem box27686_11_gram617_checked : box27686_11_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram601_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram617_run box27686_11_gram617_left_eq box27686_11_gram617_right_eq box27686_11_gram618_checked box27686_11_gram623_checked

def box27686_11_gram601 : Tree 12 := .split 0 0x0 3 7 (85926422635378) box27686_11_gram602 box27686_11_gram617
private theorem box27686_11_gram601_checked : box27686_11_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram585_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram601_run box27686_11_gram601_left_eq box27686_11_gram601_right_eq box27686_11_gram602_checked box27686_11_gram617_checked

def box27686_11_gram585 : Tree 12 := .split 0 0x0 1 10 (66143816184664) box27686_11_gram586 box27686_11_gram601
theorem box27686_11_gram585_checked : box27686_11_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram584_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram585_run box27686_11_gram585_left_eq box27686_11_gram585_right_eq box27686_11_gram586_checked box27686_11_gram601_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
