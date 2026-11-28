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
private def box30328_31_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram829_left.bind (run row30328Orientation.signs 2 0x327072a5))).map Grid.toRows)
private def box30328_31_gram830_run0 : Option (Grid 12) := box30328_31_gram830_run0Rows.map Grid.ofRows
private theorem box30328_31_gram830_run0_eq : (box30328_31_gram829_left.bind (run row30328Orientation.signs 2 0x327072a5)) = box30328_31_gram830_run0 := by decide +kernel

private theorem box30328_31_gram830_run : box30328_31_gram829_left.bind (run row30328Orientation.signs 2 0x327072a5) = box30328_31_gram830_run0 :=
  box30328_31_gram830_run0_eq

private def box30328_31_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram830_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram830_left : Option (Grid 12) := box30328_31_gram830_leftRows.map Grid.ofRows
private theorem box30328_31_gram830_left_eq : splitChild? row30328Orientation.signs box30328_31_gram830_run0 0 0 0 5 (142471575078895) false = box30328_31_gram830_left := by decide +kernel

private def box30328_31_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram830_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram830_right : Option (Grid 12) := box30328_31_gram830_rightRows.map Grid.ofRows
private theorem box30328_31_gram830_right_eq : splitChild? row30328Orientation.signs box30328_31_gram830_run0 0 0 0 5 (142471575078895) true = box30328_31_gram830_right := by decide +kernel

private def box30328_31_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram830_left.bind (run row30328Orientation.signs 1 0x6372))).map Grid.toRows)
private def box30328_31_gram831_run0 : Option (Grid 12) := box30328_31_gram831_run0Rows.map Grid.ofRows
private theorem box30328_31_gram831_run0_eq : (box30328_31_gram830_left.bind (run row30328Orientation.signs 1 0x6372)) = box30328_31_gram831_run0 := by decide +kernel

private theorem box30328_31_gram831_run : box30328_31_gram830_left.bind (run row30328Orientation.signs 1 0x6372) = box30328_31_gram831_run0 :=
  box30328_31_gram831_run0_eq

private def box30328_31_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram831_run0 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram831_left : Option (Grid 12) := box30328_31_gram831_leftRows.map Grid.ofRows
private theorem box30328_31_gram831_left_eq : splitChild? row30328Orientation.signs box30328_31_gram831_run0 0 0 0 7 (142471575078895) false = box30328_31_gram831_left := by decide +kernel

private def box30328_31_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram831_run0 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram831_right : Option (Grid 12) := box30328_31_gram831_rightRows.map Grid.ofRows
private theorem box30328_31_gram831_right_eq : splitChild? row30328Orientation.signs box30328_31_gram831_run0 0 0 0 7 (142471575078895) true = box30328_31_gram831_right := by decide +kernel

private theorem box30328_31_gram832_run : box30328_31_gram831_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram831_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram831_left

private def box30328_31_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram831_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram832_left : Option (Grid 12) := box30328_31_gram832_leftRows.map Grid.ofRows
private theorem box30328_31_gram832_left_eq : splitChild? row30328Orientation.signs box30328_31_gram831_left 0 0 5 7 (-190008291879914) false = box30328_31_gram832_left := by decide +kernel

private def box30328_31_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram831_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram832_right : Option (Grid 12) := box30328_31_gram832_rightRows.map Grid.ofRows
private theorem box30328_31_gram832_right_eq : splitChild? row30328Orientation.signs box30328_31_gram831_left 0 0 5 7 (-190008291879914) true = box30328_31_gram832_right := by decide +kernel

private def box30328_31_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram832_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram833_run0 : Option (Grid 12) := box30328_31_gram833_run0Rows.map Grid.ofRows
private theorem box30328_31_gram833_run0_eq : (box30328_31_gram832_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram833_run0 := by decide +kernel

private theorem box30328_31_gram833_run : box30328_31_gram832_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram833_run0 :=
  box30328_31_gram833_run0_eq

def box30328_31_gram833 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram833_checked : box30328_31_gram833.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram832_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram833_run (by decide +kernel)

private def box30328_31_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram832_right.bind (run row30328Orientation.signs 3 0xb2a7b2a5ba75))).map Grid.toRows)
private def box30328_31_gram834_run0 : Option (Grid 12) := box30328_31_gram834_run0Rows.map Grid.ofRows
private theorem box30328_31_gram834_run0_eq : (box30328_31_gram832_right.bind (run row30328Orientation.signs 3 0xb2a7b2a5ba75)) = box30328_31_gram834_run0 := by decide +kernel

private theorem box30328_31_gram834_run : box30328_31_gram832_right.bind (run row30328Orientation.signs 3 0xb2a7b2a5ba75) = box30328_31_gram834_run0 :=
  box30328_31_gram834_run0_eq

private def box30328_31_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram834_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram834_left : Option (Grid 12) := box30328_31_gram834_leftRows.map Grid.ofRows
private theorem box30328_31_gram834_left_eq : splitChild? row30328Orientation.signs box30328_31_gram834_run0 0 0 0 5 (131267027983804) false = box30328_31_gram834_left := by decide +kernel

private def box30328_31_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram834_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram834_right : Option (Grid 12) := box30328_31_gram834_rightRows.map Grid.ofRows
private theorem box30328_31_gram834_right_eq : splitChild? row30328Orientation.signs box30328_31_gram834_run0 0 0 0 5 (131267027983804) true = box30328_31_gram834_right := by decide +kernel

private def box30328_31_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram834_left.bind (run row30328Orientation.signs 32 0xa0b5a372b05232a0b210b073a372b3a032a0a0b5a372b05232a0b210b073b3a0a0b5a372b052b210b073b3a032a0b073b3a0a0b5b073b0526052b3a76572a372327072502150))).map Grid.toRows)
private def box30328_31_gram835_run0 : Option (Grid 12) := box30328_31_gram835_run0Rows.map Grid.ofRows
private theorem box30328_31_gram835_run0_eq : (box30328_31_gram834_left.bind (run row30328Orientation.signs 32 0xa0b5a372b05232a0b210b073a372b3a032a0a0b5a372b05232a0b210b073b3a0a0b5a372b052b210b073b3a032a0b073b3a0a0b5b073b0526052b3a76572a372327072502150)) = box30328_31_gram835_run0 := by decide +kernel

private def box30328_31_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram835_run0.bind (run row30328Orientation.signs 3 0xa0b5a372b052))).map Grid.toRows)
private def box30328_31_gram835_run32 : Option (Grid 12) := box30328_31_gram835_run32Rows.map Grid.ofRows
private theorem box30328_31_gram835_run32_eq : (box30328_31_gram835_run0.bind (run row30328Orientation.signs 3 0xa0b5a372b052)) = box30328_31_gram835_run32 := by decide +kernel

private theorem box30328_31_gram835_run : box30328_31_gram834_left.bind (run row30328Orientation.signs 35 0xa0b5a372b05232a0b210b073a372b3a032a0a0b5a372b05232a0b210b073b3a0a0b5a372b052b210b073b3a032a0b073b3a0a0b5b073b0526052b3a76572a372327072502150) = box30328_31_gram835_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa0b5a372b05232a0b210b073a372b3a032a0a0b5a372b05232a0b210b073b3a0a0b5a372b052b210b073b3a032a0b073b3a0a0b5b073b0526052b3a76572a372327072502150 box30328_31_gram835_run0_eq (box30328_31_gram835_run32_eq)

private def box30328_31_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram835_run32 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram835_left : Option (Grid 12) := box30328_31_gram835_leftRows.map Grid.ofRows
private theorem box30328_31_gram835_left_eq : splitChild? row30328Orientation.signs box30328_31_gram835_run32 0 0 0 7 (131267027983804) false = box30328_31_gram835_left := by decide +kernel

private def box30328_31_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram835_run32 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram835_right : Option (Grid 12) := box30328_31_gram835_rightRows.map Grid.ofRows
private theorem box30328_31_gram835_right_eq : splitChild? row30328Orientation.signs box30328_31_gram835_run32 0 0 0 7 (131267027983804) true = box30328_31_gram835_right := by decide +kernel

private def box30328_31_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram835_left.bind (run row30328Orientation.signs 32 0x65838563538263703270726082507630652063b880b682766073876386538730823063b882b680b68653865063b88073875365b08650532053b7b073b052605265b065a0b3a032a0b210b0736572a372a072b3a0637032707250))).map Grid.toRows)
private def box30328_31_gram836_run0 : Option (Grid 12) := box30328_31_gram836_run0Rows.map Grid.ofRows
private theorem box30328_31_gram836_run0_eq : (box30328_31_gram835_left.bind (run row30328Orientation.signs 32 0x65838563538263703270726082507630652063b880b682766073876386538730823063b882b680b68653865063b88073875365b08650532053b7b073b052605265b065a0b3a032a0b210b0736572a372a072b3a0637032707250)) = box30328_31_gram836_run0 := by decide +kernel

private def box30328_31_gram836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram836_run0.bind (run row30328Orientation.signs 13 0x65838563538263703270726082507630652063b880b682766073))).map Grid.toRows)
private def box30328_31_gram836_run32 : Option (Grid 12) := box30328_31_gram836_run32Rows.map Grid.ofRows
private theorem box30328_31_gram836_run32_eq : (box30328_31_gram836_run0.bind (run row30328Orientation.signs 13 0x65838563538263703270726082507630652063b880b682766073)) = box30328_31_gram836_run32 := by decide +kernel

private theorem box30328_31_gram836_run : box30328_31_gram835_left.bind (run row30328Orientation.signs 45 0x65838563538263703270726082507630652063b880b682766073876386538730823063b882b680b68653865063b88073875365b08650532053b7b073b052605265b065a0b3a032a0b210b0736572a372a072b3a0637032707250) = box30328_31_gram836_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x65838563538263703270726082507630652063b880b682766073876386538730823063b882b680b68653865063b88073875365b08650532053b7b073b052605265b065a0b3a032a0b210b0736572a372a072b3a0637032707250 box30328_31_gram836_run0_eq (box30328_31_gram836_run32_eq)

def box30328_31_gram836 : Tree 12 := .close 45 0x65838563538263703270726082507630652063b880b682766073876386538730823063b882b680b68653865063b88073875365b08650532053b7b073b052605265b065a0b3a032a0b210b0736572a372a072b3a0637032707250
private theorem box30328_31_gram836_checked : box30328_31_gram836.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram835_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram836_run (by decide +kernel)

private def box30328_31_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram835_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram837_run0 : Option (Grid 12) := box30328_31_gram837_run0Rows.map Grid.ofRows
private theorem box30328_31_gram837_run0_eq : (box30328_31_gram835_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram837_run0 := by decide +kernel

private theorem box30328_31_gram837_run : box30328_31_gram835_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram837_run0 :=
  box30328_31_gram837_run0_eq

def box30328_31_gram837 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram837_checked : box30328_31_gram837.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram835_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram837_run (by decide +kernel)

def box30328_31_gram835 : Tree 12 := .split 35 0xa0b5a372b05232a0b210b073a372b3a032a0a0b5a372b05232a0b210b073b3a0a0b5a372b052b210b073b3a032a0b073b3a0a0b5b073b0526052b3a76572a372327072502150 0 7 (131267027983804) box30328_31_gram836 box30328_31_gram837
private theorem box30328_31_gram835_checked : box30328_31_gram835.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram834_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram835_run box30328_31_gram835_left_eq box30328_31_gram835_right_eq box30328_31_gram836_checked box30328_31_gram837_checked

private def box30328_31_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram834_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram838_run0 : Option (Grid 12) := box30328_31_gram838_run0Rows.map Grid.ofRows
private theorem box30328_31_gram838_run0_eq : (box30328_31_gram834_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram838_run0 := by decide +kernel

private theorem box30328_31_gram838_run : box30328_31_gram834_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram838_run0 :=
  box30328_31_gram838_run0_eq

def box30328_31_gram838 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram838_checked : box30328_31_gram838.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram834_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram838_run (by decide +kernel)

def box30328_31_gram834 : Tree 12 := .split 3 0xb2a7b2a5ba75 0 5 (131267027983804) box30328_31_gram835 box30328_31_gram838
private theorem box30328_31_gram834_checked : box30328_31_gram834.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram832_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram834_run box30328_31_gram834_left_eq box30328_31_gram834_right_eq box30328_31_gram835_checked box30328_31_gram838_checked

def box30328_31_gram832 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram833 box30328_31_gram834
private theorem box30328_31_gram832_checked : box30328_31_gram832.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram831_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram832_run box30328_31_gram832_left_eq box30328_31_gram832_right_eq box30328_31_gram833_checked box30328_31_gram834_checked

private def box30328_31_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram831_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram839_run0 : Option (Grid 12) := box30328_31_gram839_run0Rows.map Grid.ofRows
private theorem box30328_31_gram839_run0_eq : (box30328_31_gram831_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram839_run0 := by decide +kernel

private theorem box30328_31_gram839_run : box30328_31_gram831_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram839_run0 :=
  box30328_31_gram839_run0_eq

def box30328_31_gram839 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram839_checked : box30328_31_gram839.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram831_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram839_run (by decide +kernel)

def box30328_31_gram831 : Tree 12 := .split 1 0x6372 0 7 (142471575078895) box30328_31_gram832 box30328_31_gram839
private theorem box30328_31_gram831_checked : box30328_31_gram831.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram830_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram831_run box30328_31_gram831_left_eq box30328_31_gram831_right_eq box30328_31_gram832_checked box30328_31_gram839_checked

private def box30328_31_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram830_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram840_run0 : Option (Grid 12) := box30328_31_gram840_run0Rows.map Grid.ofRows
private theorem box30328_31_gram840_run0_eq : (box30328_31_gram830_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram840_run0 := by decide +kernel

private theorem box30328_31_gram840_run : box30328_31_gram830_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram840_run0 :=
  box30328_31_gram840_run0_eq

def box30328_31_gram840 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram840_checked : box30328_31_gram840.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram830_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram840_run (by decide +kernel)

def box30328_31_gram830 : Tree 12 := .split 2 0x327072a5 0 5 (142471575078895) box30328_31_gram831 box30328_31_gram840
theorem box30328_31_gram830_checked : box30328_31_gram830.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram829_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram830_run box30328_31_gram830_left_eq box30328_31_gram830_right_eq box30328_31_gram831_checked box30328_31_gram840_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
