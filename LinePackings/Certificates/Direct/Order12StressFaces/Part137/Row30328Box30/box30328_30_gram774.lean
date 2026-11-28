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
private def box30328_30_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram773_left.bind (run row30328Orientation.signs 2 0x327072a5))).map Grid.toRows)
private def box30328_30_gram774_run0 : Option (Grid 12) := box30328_30_gram774_run0Rows.map Grid.ofRows
private theorem box30328_30_gram774_run0_eq : (box30328_30_gram773_left.bind (run row30328Orientation.signs 2 0x327072a5)) = box30328_30_gram774_run0 := by decide +kernel

private theorem box30328_30_gram774_run : box30328_30_gram773_left.bind (run row30328Orientation.signs 2 0x327072a5) = box30328_30_gram774_run0 :=
  box30328_30_gram774_run0_eq

private def box30328_30_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram774_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram774_left : Option (Grid 12) := box30328_30_gram774_leftRows.map Grid.ofRows
private theorem box30328_30_gram774_left_eq : splitChild? row30328Orientation.signs box30328_30_gram774_run0 0 0 0 5 (142149976792583) false = box30328_30_gram774_left := by decide +kernel

private def box30328_30_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram774_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram774_right : Option (Grid 12) := box30328_30_gram774_rightRows.map Grid.ofRows
private theorem box30328_30_gram774_right_eq : splitChild? row30328Orientation.signs box30328_30_gram774_run0 0 0 0 5 (142149976792583) true = box30328_30_gram774_right := by decide +kernel

private def box30328_30_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram774_left.bind (run row30328Orientation.signs 1 0x6372))).map Grid.toRows)
private def box30328_30_gram775_run0 : Option (Grid 12) := box30328_30_gram775_run0Rows.map Grid.ofRows
private theorem box30328_30_gram775_run0_eq : (box30328_30_gram774_left.bind (run row30328Orientation.signs 1 0x6372)) = box30328_30_gram775_run0 := by decide +kernel

private theorem box30328_30_gram775_run : box30328_30_gram774_left.bind (run row30328Orientation.signs 1 0x6372) = box30328_30_gram775_run0 :=
  box30328_30_gram775_run0_eq

private def box30328_30_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram775_run0 0 0 0 7 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram775_left : Option (Grid 12) := box30328_30_gram775_leftRows.map Grid.ofRows
private theorem box30328_30_gram775_left_eq : splitChild? row30328Orientation.signs box30328_30_gram775_run0 0 0 0 7 (142149976792583) false = box30328_30_gram775_left := by decide +kernel

private def box30328_30_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram775_run0 0 0 0 7 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram775_right : Option (Grid 12) := box30328_30_gram775_rightRows.map Grid.ofRows
private theorem box30328_30_gram775_right_eq : splitChild? row30328Orientation.signs box30328_30_gram775_run0 0 0 0 7 (142149976792583) true = box30328_30_gram775_right := by decide +kernel

private theorem box30328_30_gram776_run : box30328_30_gram775_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram775_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram775_left

private def box30328_30_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram775_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
private def box30328_30_gram776_left : Option (Grid 12) := box30328_30_gram776_leftRows.map Grid.ofRows
private theorem box30328_30_gram776_left_eq : splitChild? row30328Orientation.signs box30328_30_gram775_left 0 0 5 7 (-189682446628139) false = box30328_30_gram776_left := by decide +kernel

private def box30328_30_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram775_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
private def box30328_30_gram776_right : Option (Grid 12) := box30328_30_gram776_rightRows.map Grid.ofRows
private theorem box30328_30_gram776_right_eq : splitChild? row30328Orientation.signs box30328_30_gram775_left 0 0 5 7 (-189682446628139) true = box30328_30_gram776_right := by decide +kernel

private def box30328_30_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram776_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram777_run0 : Option (Grid 12) := box30328_30_gram777_run0Rows.map Grid.ofRows
private theorem box30328_30_gram777_run0_eq : (box30328_30_gram776_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram777_run0 := by decide +kernel

private theorem box30328_30_gram777_run : box30328_30_gram776_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram777_run0 :=
  box30328_30_gram777_run0_eq

def box30328_30_gram777 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram777_checked : box30328_30_gram777.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram776_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram777_run (by decide +kernel)

private def box30328_30_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram776_right.bind (run row30328Orientation.signs 3 0xb2a7b2a5ba75))).map Grid.toRows)
private def box30328_30_gram778_run0 : Option (Grid 12) := box30328_30_gram778_run0Rows.map Grid.ofRows
private theorem box30328_30_gram778_run0_eq : (box30328_30_gram776_right.bind (run row30328Orientation.signs 3 0xb2a7b2a5ba75)) = box30328_30_gram778_run0 := by decide +kernel

private theorem box30328_30_gram778_run : box30328_30_gram776_right.bind (run row30328Orientation.signs 3 0xb2a7b2a5ba75) = box30328_30_gram778_run0 :=
  box30328_30_gram778_run0_eq

private def box30328_30_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram778_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram778_left : Option (Grid 12) := box30328_30_gram778_leftRows.map Grid.ofRows
private theorem box30328_30_gram778_left_eq : splitChild? row30328Orientation.signs box30328_30_gram778_run0 0 0 0 5 (130922616308685) false = box30328_30_gram778_left := by decide +kernel

private def box30328_30_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram778_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram778_right : Option (Grid 12) := box30328_30_gram778_rightRows.map Grid.ofRows
private theorem box30328_30_gram778_right_eq : splitChild? row30328Orientation.signs box30328_30_gram778_run0 0 0 0 5 (130922616308685) true = box30328_30_gram778_right := by decide +kernel

private def box30328_30_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram778_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0b0736052b3a06572a372a072b052327072502150))).map Grid.toRows)
private def box30328_30_gram779_run0 : Option (Grid 12) := box30328_30_gram779_run0Rows.map Grid.ofRows
private theorem box30328_30_gram779_run0_eq : (box30328_30_gram778_left.bind (run row30328Orientation.signs 32 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0b0736052b3a06572a372a072b052327072502150)) = box30328_30_gram779_run0 := by decide +kernel

private def box30328_30_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram779_run0.bind (run row30328Orientation.signs 9 0xa0b5b073a372b052b3a032a0b210a0b5b073))).map Grid.toRows)
private def box30328_30_gram779_run32 : Option (Grid 12) := box30328_30_gram779_run32Rows.map Grid.ofRows
private theorem box30328_30_gram779_run32_eq : (box30328_30_gram779_run0.bind (run row30328Orientation.signs 9 0xa0b5b073a372b052b3a032a0b210a0b5b073)) = box30328_30_gram779_run32 := by decide +kernel

private theorem box30328_30_gram779_run : box30328_30_gram778_left.bind (run row30328Orientation.signs 41 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0b0736052b3a06572a372a072b052327072502150) = box30328_30_gram779_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0b0736052b3a06572a372a072b052327072502150 box30328_30_gram779_run0_eq (box30328_30_gram779_run32_eq)

private def box30328_30_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram779_run32 0 0 0 7 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram779_left : Option (Grid 12) := box30328_30_gram779_leftRows.map Grid.ofRows
private theorem box30328_30_gram779_left_eq : splitChild? row30328Orientation.signs box30328_30_gram779_run32 0 0 0 7 (130922616308685) false = box30328_30_gram779_left := by decide +kernel

private def box30328_30_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram779_run32 0 0 0 7 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram779_right : Option (Grid 12) := box30328_30_gram779_rightRows.map Grid.ofRows
private theorem box30328_30_gram779_right_eq : splitChild? row30328Orientation.signs box30328_30_gram779_run32 0 0 0 7 (130922616308685) true = box30328_30_gram779_right := by decide +kernel

private def box30328_30_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram779_left.bind (run row30328Orientation.signs 32 0x65838563538263703270726082507630652063b880b6827660738763865387328730823063b882b680b68653865063b88073875365b08650532053b7b073605265b065a0b3a032a0b0736572a372a072b052b3a0637032707250b210))).map Grid.toRows)
private def box30328_30_gram780_run0 : Option (Grid 12) := box30328_30_gram780_run0Rows.map Grid.ofRows
private theorem box30328_30_gram780_run0_eq : (box30328_30_gram779_left.bind (run row30328Orientation.signs 32 0x65838563538263703270726082507630652063b880b6827660738763865387328730823063b882b680b68653865063b88073875365b08650532053b7b073605265b065a0b3a032a0b0736572a372a072b052b3a0637032707250b210)) = box30328_30_gram780_run0 := by decide +kernel

private def box30328_30_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram780_run0.bind (run row30328Orientation.signs 14 0x65838563538263703270726082507630652063b880b6827660738763))).map Grid.toRows)
private def box30328_30_gram780_run32 : Option (Grid 12) := box30328_30_gram780_run32Rows.map Grid.ofRows
private theorem box30328_30_gram780_run32_eq : (box30328_30_gram780_run0.bind (run row30328Orientation.signs 14 0x65838563538263703270726082507630652063b880b6827660738763)) = box30328_30_gram780_run32 := by decide +kernel

private theorem box30328_30_gram780_run : box30328_30_gram779_left.bind (run row30328Orientation.signs 46 0x65838563538263703270726082507630652063b880b6827660738763865387328730823063b882b680b68653865063b88073875365b08650532053b7b073605265b065a0b3a032a0b0736572a372a072b052b3a0637032707250b210) = box30328_30_gram780_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x65838563538263703270726082507630652063b880b6827660738763865387328730823063b882b680b68653865063b88073875365b08650532053b7b073605265b065a0b3a032a0b0736572a372a072b052b3a0637032707250b210 box30328_30_gram780_run0_eq (box30328_30_gram780_run32_eq)

def box30328_30_gram780 : Tree 12 := .close 46 0x65838563538263703270726082507630652063b880b6827660738763865387328730823063b882b680b68653865063b88073875365b08650532053b7b073605265b065a0b3a032a0b0736572a372a072b052b3a0637032707250b210
private theorem box30328_30_gram780_checked : box30328_30_gram780.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram779_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram780_run (by decide +kernel)

private def box30328_30_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram779_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram781_run0 : Option (Grid 12) := box30328_30_gram781_run0Rows.map Grid.ofRows
private theorem box30328_30_gram781_run0_eq : (box30328_30_gram779_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram781_run0 := by decide +kernel

private theorem box30328_30_gram781_run : box30328_30_gram779_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram781_run0 :=
  box30328_30_gram781_run0_eq

def box30328_30_gram781 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram781_checked : box30328_30_gram781.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram779_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram781_run (by decide +kernel)

def box30328_30_gram779 : Tree 12 := .split 41 0xa0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073a372b052b3a032a0b210a0b5b073b052b3a0b210a0b5b073b052b3a0b210b073b3a0b0736052b3a06572a372a072b052327072502150 0 7 (130922616308685) box30328_30_gram780 box30328_30_gram781
private theorem box30328_30_gram779_checked : box30328_30_gram779.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram778_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram779_run box30328_30_gram779_left_eq box30328_30_gram779_right_eq box30328_30_gram780_checked box30328_30_gram781_checked

private def box30328_30_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram778_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram782_run0 : Option (Grid 12) := box30328_30_gram782_run0Rows.map Grid.ofRows
private theorem box30328_30_gram782_run0_eq : (box30328_30_gram778_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram782_run0 := by decide +kernel

private theorem box30328_30_gram782_run : box30328_30_gram778_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram782_run0 :=
  box30328_30_gram782_run0_eq

def box30328_30_gram782 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram782_checked : box30328_30_gram782.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram778_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram782_run (by decide +kernel)

def box30328_30_gram778 : Tree 12 := .split 3 0xb2a7b2a5ba75 0 5 (130922616308685) box30328_30_gram779 box30328_30_gram782
private theorem box30328_30_gram778_checked : box30328_30_gram778.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram776_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram778_run box30328_30_gram778_left_eq box30328_30_gram778_right_eq box30328_30_gram779_checked box30328_30_gram782_checked

def box30328_30_gram776 : Tree 12 := .split 0 0x0 5 7 (-189682446628139) box30328_30_gram777 box30328_30_gram778
private theorem box30328_30_gram776_checked : box30328_30_gram776.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram775_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram776_run box30328_30_gram776_left_eq box30328_30_gram776_right_eq box30328_30_gram777_checked box30328_30_gram778_checked

private def box30328_30_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram775_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram783_run0 : Option (Grid 12) := box30328_30_gram783_run0Rows.map Grid.ofRows
private theorem box30328_30_gram783_run0_eq : (box30328_30_gram775_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram783_run0 := by decide +kernel

private theorem box30328_30_gram783_run : box30328_30_gram775_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram783_run0 :=
  box30328_30_gram783_run0_eq

def box30328_30_gram783 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram783_checked : box30328_30_gram783.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram775_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram783_run (by decide +kernel)

def box30328_30_gram775 : Tree 12 := .split 1 0x6372 0 7 (142149976792583) box30328_30_gram776 box30328_30_gram783
private theorem box30328_30_gram775_checked : box30328_30_gram775.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram774_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram775_run box30328_30_gram775_left_eq box30328_30_gram775_right_eq box30328_30_gram776_checked box30328_30_gram783_checked

private def box30328_30_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram774_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram784_run0 : Option (Grid 12) := box30328_30_gram784_run0Rows.map Grid.ofRows
private theorem box30328_30_gram784_run0_eq : (box30328_30_gram774_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram784_run0 := by decide +kernel

private theorem box30328_30_gram784_run : box30328_30_gram774_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram784_run0 :=
  box30328_30_gram784_run0_eq

def box30328_30_gram784 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram784_checked : box30328_30_gram784.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram774_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram784_run (by decide +kernel)

def box30328_30_gram774 : Tree 12 := .split 2 0x327072a5 0 5 (142149976792583) box30328_30_gram775 box30328_30_gram784
theorem box30328_30_gram774_checked : box30328_30_gram774.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram773_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram774_run box30328_30_gram774_left_eq box30328_30_gram774_right_eq box30328_30_gram775_checked box30328_30_gram784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
