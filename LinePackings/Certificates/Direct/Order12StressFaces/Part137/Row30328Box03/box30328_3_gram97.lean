module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram77_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_3_gram97_run0 : Option (Grid 12) := box30328_3_gram97_run0Rows.map Grid.ofRows
private theorem box30328_3_gram97_run0_eq : (box30328_3_gram77_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_3_gram97_run0 := by decide +kernel

private theorem box30328_3_gram97_run : box30328_3_gram77_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_3_gram97_run0 :=
  box30328_3_gram97_run0_eq

private def box30328_3_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram97_run0 0 0 0 5 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram97_left : Option (Grid 12) := box30328_3_gram97_leftRows.map Grid.ofRows
private theorem box30328_3_gram97_left_eq : splitChild? row30328Orientation.signs box30328_3_gram97_run0 0 0 0 5 (133535555458154) false = box30328_3_gram97_left := by decide +kernel

private def box30328_3_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram97_run0 0 0 0 5 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram97_right : Option (Grid 12) := box30328_3_gram97_rightRows.map Grid.ofRows
private theorem box30328_3_gram97_right_eq : splitChild? row30328Orientation.signs box30328_3_gram97_run0 0 0 0 5 (133535555458154) true = box30328_3_gram97_right := by decide +kernel

private def box30328_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram97_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_3_gram98_run0 : Option (Grid 12) := box30328_3_gram98_run0Rows.map Grid.ofRows
private theorem box30328_3_gram98_run0_eq : (box30328_3_gram97_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_3_gram98_run0 := by decide +kernel

private theorem box30328_3_gram98_run : box30328_3_gram97_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_3_gram98_run0 :=
  box30328_3_gram98_run0_eq

private def box30328_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram98_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram98_left : Option (Grid 12) := box30328_3_gram98_leftRows.map Grid.ofRows
private theorem box30328_3_gram98_left_eq : splitChild? row30328Orientation.signs box30328_3_gram98_run0 0 0 0 7 (86208089128671) false = box30328_3_gram98_left := by decide +kernel

private def box30328_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram98_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram98_right : Option (Grid 12) := box30328_3_gram98_rightRows.map Grid.ofRows
private theorem box30328_3_gram98_right_eq : splitChild? row30328Orientation.signs box30328_3_gram98_run0 0 0 0 7 (86208089128671) true = box30328_3_gram98_right := by decide +kernel

private def box30328_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram98_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_3_gram99_run0 : Option (Grid 12) := box30328_3_gram99_run0Rows.map Grid.ofRows
private theorem box30328_3_gram99_run0_eq : (box30328_3_gram98_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_3_gram99_run0 := by decide +kernel

private theorem box30328_3_gram99_run : box30328_3_gram98_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_3_gram99_run0 :=
  box30328_3_gram99_run0_eq

private def box30328_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram99_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram99_left : Option (Grid 12) := box30328_3_gram99_leftRows.map Grid.ofRows
private theorem box30328_3_gram99_left_eq : splitChild? row30328Orientation.signs box30328_3_gram99_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram99_left := by decide +kernel

private def box30328_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram99_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram99_right : Option (Grid 12) := box30328_3_gram99_rightRows.map Grid.ofRows
private theorem box30328_3_gram99_right_eq : splitChild? row30328Orientation.signs box30328_3_gram99_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram99_right := by decide +kernel

private def box30328_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram99_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram100_run0 : Option (Grid 12) := box30328_3_gram100_run0Rows.map Grid.ofRows
private theorem box30328_3_gram100_run0_eq : (box30328_3_gram99_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_3_gram100_run0 := by decide +kernel

private theorem box30328_3_gram100_run : box30328_3_gram99_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_3_gram100_run0 :=
  box30328_3_gram100_run0_eq

def box30328_3_gram100 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_3_gram100_checked : box30328_3_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram99_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram100_run (by decide +kernel)

private def box30328_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram99_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_3_gram101_run0 : Option (Grid 12) := box30328_3_gram101_run0Rows.map Grid.ofRows
private theorem box30328_3_gram101_run0_eq : (box30328_3_gram99_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_3_gram101_run0 := by decide +kernel

private theorem box30328_3_gram101_run : box30328_3_gram99_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75) = box30328_3_gram101_run0 :=
  box30328_3_gram101_run0_eq

def box30328_3_gram101 : Tree 12 := .close 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_3_gram101_checked : box30328_3_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram99_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram101_run (by decide +kernel)

def box30328_3_gram99 : Tree 12 := .split 1 0xb0a7 5 7 (-135729048382044) box30328_3_gram100 box30328_3_gram101
private theorem box30328_3_gram99_checked : box30328_3_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram98_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram99_run box30328_3_gram99_left_eq box30328_3_gram99_right_eq box30328_3_gram100_checked box30328_3_gram101_checked

private def box30328_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram98_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_3_gram102_run0 : Option (Grid 12) := box30328_3_gram102_run0Rows.map Grid.ofRows
private theorem box30328_3_gram102_run0_eq : (box30328_3_gram98_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_3_gram102_run0 := by decide +kernel

private theorem box30328_3_gram102_run : box30328_3_gram98_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_3_gram102_run0 :=
  box30328_3_gram102_run0_eq

private def box30328_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram102_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram102_left : Option (Grid 12) := box30328_3_gram102_leftRows.map Grid.ofRows
private theorem box30328_3_gram102_left_eq : splitChild? row30328Orientation.signs box30328_3_gram102_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram102_left := by decide +kernel

private def box30328_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram102_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram102_right : Option (Grid 12) := box30328_3_gram102_rightRows.map Grid.ofRows
private theorem box30328_3_gram102_right_eq : splitChild? row30328Orientation.signs box30328_3_gram102_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram102_right := by decide +kernel

private def box30328_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram102_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram103_run0 : Option (Grid 12) := box30328_3_gram103_run0Rows.map Grid.ofRows
private theorem box30328_3_gram103_run0_eq : (box30328_3_gram102_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_3_gram103_run0 := by decide +kernel

private theorem box30328_3_gram103_run : box30328_3_gram102_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_3_gram103_run0 :=
  box30328_3_gram103_run0_eq

def box30328_3_gram103 : Tree 12 := .close 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_3_gram103_checked : box30328_3_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram102_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram103_run (by decide +kernel)

private def box30328_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram102_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_3_gram104_run0 : Option (Grid 12) := box30328_3_gram104_run0Rows.map Grid.ofRows
private theorem box30328_3_gram104_run0_eq : (box30328_3_gram102_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_3_gram104_run0 := by decide +kernel

private theorem box30328_3_gram104_run : box30328_3_gram102_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_3_gram104_run0 :=
  box30328_3_gram104_run0_eq

def box30328_3_gram104 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_3_gram104_checked : box30328_3_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram102_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram104_run (by decide +kernel)

def box30328_3_gram102 : Tree 12 := .split 3 0x7120a0737230 5 7 (-135729048382044) box30328_3_gram103 box30328_3_gram104
private theorem box30328_3_gram102_checked : box30328_3_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram98_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram102_run box30328_3_gram102_left_eq box30328_3_gram102_right_eq box30328_3_gram103_checked box30328_3_gram104_checked

def box30328_3_gram98 : Tree 12 := .split 3 0xb052a0512150 0 7 (86208089128671) box30328_3_gram99 box30328_3_gram102
private theorem box30328_3_gram98_checked : box30328_3_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram97_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram98_run box30328_3_gram98_left_eq box30328_3_gram98_right_eq box30328_3_gram99_checked box30328_3_gram102_checked

private def box30328_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram97_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150))).map Grid.toRows)
private def box30328_3_gram105_run0 : Option (Grid 12) := box30328_3_gram105_run0Rows.map Grid.ofRows
private theorem box30328_3_gram105_run0_eq : (box30328_3_gram97_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150)) = box30328_3_gram105_run0 := by decide +kernel

private theorem box30328_3_gram105_run : box30328_3_gram97_right.bind (run row30328Orientation.signs 5 0xa051a152b052b2512150) = box30328_3_gram105_run0 :=
  box30328_3_gram105_run0_eq

private def box30328_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram105_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram105_left : Option (Grid 12) := box30328_3_gram105_leftRows.map Grid.ofRows
private theorem box30328_3_gram105_left_eq : splitChild? row30328Orientation.signs box30328_3_gram105_run0 0 0 0 7 (86208089128671) false = box30328_3_gram105_left := by decide +kernel

private def box30328_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram105_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram105_right : Option (Grid 12) := box30328_3_gram105_rightRows.map Grid.ofRows
private theorem box30328_3_gram105_right_eq : splitChild? row30328Orientation.signs box30328_3_gram105_run0 0 0 0 7 (86208089128671) true = box30328_3_gram105_right := by decide +kernel

private theorem box30328_3_gram106_run : box30328_3_gram105_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram105_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram105_left

private def box30328_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram105_left 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram106_left : Option (Grid 12) := box30328_3_gram106_leftRows.map Grid.ofRows
private theorem box30328_3_gram106_left_eq : splitChild? row30328Orientation.signs box30328_3_gram105_left 0 0 5 7 (-135729048382044) false = box30328_3_gram106_left := by decide +kernel

private def box30328_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram105_left 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram106_right : Option (Grid 12) := box30328_3_gram106_rightRows.map Grid.ofRows
private theorem box30328_3_gram106_right_eq : splitChild? row30328Orientation.signs box30328_3_gram105_left 0 0 5 7 (-135729048382044) true = box30328_3_gram106_right := by decide +kernel

private def box30328_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram106_left.bind (run row30328Orientation.signs 15 0x20a7a2b572b5b275a075b271a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram107_run0 : Option (Grid 12) := box30328_3_gram107_run0Rows.map Grid.ofRows
private theorem box30328_3_gram107_run0_eq : (box30328_3_gram106_left.bind (run row30328Orientation.signs 15 0x20a7a2b572b5b275a075b271a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_3_gram107_run0 := by decide +kernel

private theorem box30328_3_gram107_run : box30328_3_gram106_left.bind (run row30328Orientation.signs 15 0x20a7a2b572b5b275a075b271a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_3_gram107_run0 :=
  box30328_3_gram107_run0_eq

def box30328_3_gram107 : Tree 12 := .close 15 0x20a7a2b572b5b275a075b271a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_3_gram107_checked : box30328_3_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram106_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram107_run (by decide +kernel)

private def box30328_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram106_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_3_gram108_run0 : Option (Grid 12) := box30328_3_gram108_run0Rows.map Grid.ofRows
private theorem box30328_3_gram108_run0_eq : (box30328_3_gram106_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75)) = box30328_3_gram108_run0 := by decide +kernel

private theorem box30328_3_gram108_run : box30328_3_gram106_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75) = box30328_3_gram108_run0 :=
  box30328_3_gram108_run0_eq

def box30328_3_gram108 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75
private theorem box30328_3_gram108_checked : box30328_3_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram108_run (by decide +kernel)

def box30328_3_gram106 : Tree 12 := .split 0 0x0 5 7 (-135729048382044) box30328_3_gram107 box30328_3_gram108
private theorem box30328_3_gram106_checked : box30328_3_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram105_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram106_run box30328_3_gram106_left_eq box30328_3_gram106_right_eq box30328_3_gram107_checked box30328_3_gram108_checked

private def box30328_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram105_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_3_gram109_run0 : Option (Grid 12) := box30328_3_gram109_run0Rows.map Grid.ofRows
private theorem box30328_3_gram109_run0_eq : (box30328_3_gram105_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_3_gram109_run0 := by decide +kernel

private theorem box30328_3_gram109_run : box30328_3_gram105_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_3_gram109_run0 :=
  box30328_3_gram109_run0_eq

private def box30328_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram109_run0 0 0 5 7 (-135729048382044) false).map Grid.toRows)
private def box30328_3_gram109_left : Option (Grid 12) := box30328_3_gram109_leftRows.map Grid.ofRows
private theorem box30328_3_gram109_left_eq : splitChild? row30328Orientation.signs box30328_3_gram109_run0 0 0 5 7 (-135729048382044) false = box30328_3_gram109_left := by decide +kernel

private def box30328_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram109_run0 0 0 5 7 (-135729048382044) true).map Grid.toRows)
private def box30328_3_gram109_right : Option (Grid 12) := box30328_3_gram109_rightRows.map Grid.ofRows
private theorem box30328_3_gram109_right_eq : splitChild? row30328Orientation.signs box30328_3_gram109_run0 0 0 5 7 (-135729048382044) true = box30328_3_gram109_right := by decide +kernel

private def box30328_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram109_left.bind (run row30328Orientation.signs 32 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b571a5a372b052b271a051a1b072a032707120b0a772b571a5a072b271a051a1b072a072b5a072b052b27172a0b0a7a0b571a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram110_run0 : Option (Grid 12) := box30328_3_gram110_run0Rows.map Grid.ofRows
private theorem box30328_3_gram110_run0_eq : (box30328_3_gram109_left.bind (run row30328Orientation.signs 32 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b571a5a372b052b271a051a1b072a032707120b0a772b571a5a072b271a051a1b072a072b5a072b052b27172a0b0a7a0b571a5b052a051712072b5a1b5b2a5ba75)) = box30328_3_gram110_run0 := by decide +kernel

private def box30328_3_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram110_run0.bind (run row30328Orientation.signs 32 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b5))).map Grid.toRows)
private def box30328_3_gram110_run32 : Option (Grid 12) := box30328_3_gram110_run32Rows.map Grid.ofRows
private theorem box30328_3_gram110_run32_eq : (box30328_3_gram110_run0.bind (run row30328Orientation.signs 32 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b5)) = box30328_3_gram110_run32 := by decide +kernel

private def box30328_3_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram110_run32.bind (run row30328Orientation.signs 14 0x865353828572637287327632653272a032a063b853b782b6a2b58675))).map Grid.toRows)
private def box30328_3_gram110_run64 : Option (Grid 12) := box30328_3_gram110_run64Rows.map Grid.ofRows
private theorem box30328_3_gram110_run64_eq : (box30328_3_gram110_run32.bind (run row30328Orientation.signs 14 0x865353828572637287327632653272a032a063b853b782b6a2b58675)) = box30328_3_gram110_run64 := by decide +kernel

private theorem box30328_3_gram110_run : box30328_3_gram109_left.bind (run row30328Orientation.signs 78 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b571a5a372b052b271a051a1b072a032707120b0a772b571a5a072b271a051a1b072a072b5a072b052b27172a0b0a7a0b571a5b052a051712072b5a1b5b2a5ba75) = box30328_3_gram110_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b571a5a372b052b271a051a1b072a032707120b0a772b571a5a072b271a051a1b072a072b5a072b052b27172a0b0a7a0b571a5b052a051712072b5a1b5b2a5ba75 box30328_3_gram110_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b5 box30328_3_gram110_run32_eq (box30328_3_gram110_run64_eq))

def box30328_3_gram110 : Tree 12 := .close 78 0x865353828572637287327632653272a032a063b853b782b6a2b58675b27582a3a8738273a8536572a372a07272a032a0b310531053b7a2b572b5b1a5b275a175a3723172a072b071a051a1b071b0b3a0b2a072a032a0a0b7b0a772b571a5a372b052b271a051a1b072a032707120b0a772b571a5a072b271a051a1b072a072b5a072b052b27172a0b0a7a0b571a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_3_gram110_checked : box30328_3_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram109_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram110_run (by decide +kernel)

private def box30328_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram109_right.bind (run row30328Orientation.signs 20 0x50b7b0a770a5a075b052a051b2a0a120a0b7b052b210b0a7a051a120a0b7a0b5b052b210b0a7ba75))).map Grid.toRows)
private def box30328_3_gram111_run0 : Option (Grid 12) := box30328_3_gram111_run0Rows.map Grid.ofRows
private theorem box30328_3_gram111_run0_eq : (box30328_3_gram109_right.bind (run row30328Orientation.signs 20 0x50b7b0a770a5a075b052a051b2a0a120a0b7b052b210b0a7a051a120a0b7a0b5b052b210b0a7ba75)) = box30328_3_gram111_run0 := by decide +kernel

private theorem box30328_3_gram111_run : box30328_3_gram109_right.bind (run row30328Orientation.signs 20 0x50b7b0a770a5a075b052a051b2a0a120a0b7b052b210b0a7a051a120a0b7a0b5b052b210b0a7ba75) = box30328_3_gram111_run0 :=
  box30328_3_gram111_run0_eq

def box30328_3_gram111 : Tree 12 := .close 20 0x50b7b0a770a5a075b052a051b2a0a120a0b7b052b210b0a7a051a120a0b7a0b5b052b210b0a7ba75
private theorem box30328_3_gram111_checked : box30328_3_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram109_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram111_run (by decide +kernel)

def box30328_3_gram109 : Tree 12 := .split 1 0xa073 5 7 (-135729048382044) box30328_3_gram110 box30328_3_gram111
private theorem box30328_3_gram109_checked : box30328_3_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram109_run box30328_3_gram109_left_eq box30328_3_gram109_right_eq box30328_3_gram110_checked box30328_3_gram111_checked

def box30328_3_gram105 : Tree 12 := .split 5 0xa051a152b052b2512150 0 7 (86208089128671) box30328_3_gram106 box30328_3_gram109
private theorem box30328_3_gram105_checked : box30328_3_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram105_run box30328_3_gram105_left_eq box30328_3_gram105_right_eq box30328_3_gram106_checked box30328_3_gram109_checked

def box30328_3_gram97 : Tree 12 := .split 2 0xb2a5ba75 0 5 (133535555458154) box30328_3_gram98 box30328_3_gram105
theorem box30328_3_gram97_checked : box30328_3_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram97_run box30328_3_gram97_left_eq box30328_3_gram97_right_eq box30328_3_gram98_checked box30328_3_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
