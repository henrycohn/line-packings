module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram79_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram99_run0 : Option (Grid 12) := box30328_4_gram99_run0Rows.map Grid.ofRows
private theorem box30328_4_gram99_run0_eq : (box30328_4_gram79_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_4_gram99_run0 := by decide +kernel

private theorem box30328_4_gram99_run : box30328_4_gram79_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_4_gram99_run0 :=
  box30328_4_gram99_run0_eq

private def box30328_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram99_run0 0 0 0 5 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram99_left : Option (Grid 12) := box30328_4_gram99_leftRows.map Grid.ofRows
private theorem box30328_4_gram99_left_eq : splitChild? row30328Orientation.signs box30328_4_gram99_run0 0 0 0 5 (133852244287610) false = box30328_4_gram99_left := by decide +kernel

private def box30328_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram99_run0 0 0 0 5 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram99_right : Option (Grid 12) := box30328_4_gram99_rightRows.map Grid.ofRows
private theorem box30328_4_gram99_right_eq : splitChild? row30328Orientation.signs box30328_4_gram99_run0 0 0 0 5 (133852244287610) true = box30328_4_gram99_right := by decide +kernel

private def box30328_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram99_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_4_gram100_run0 : Option (Grid 12) := box30328_4_gram100_run0Rows.map Grid.ofRows
private theorem box30328_4_gram100_run0_eq : (box30328_4_gram99_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_4_gram100_run0 := by decide +kernel

private theorem box30328_4_gram100_run : box30328_4_gram99_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_4_gram100_run0 :=
  box30328_4_gram100_run0_eq

private def box30328_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram100_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram100_left : Option (Grid 12) := box30328_4_gram100_leftRows.map Grid.ofRows
private theorem box30328_4_gram100_left_eq : splitChild? row30328Orientation.signs box30328_4_gram100_run0 0 0 0 7 (86612758542120) false = box30328_4_gram100_left := by decide +kernel

private def box30328_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram100_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram100_right : Option (Grid 12) := box30328_4_gram100_rightRows.map Grid.ofRows
private theorem box30328_4_gram100_right_eq : splitChild? row30328Orientation.signs box30328_4_gram100_run0 0 0 0 7 (86612758542120) true = box30328_4_gram100_right := by decide +kernel

private def box30328_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram100_left.bind (run row30328Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30328_4_gram101_run0 : Option (Grid 12) := box30328_4_gram101_run0Rows.map Grid.ofRows
private theorem box30328_4_gram101_run0_eq : (box30328_4_gram100_left.bind (run row30328Orientation.signs 1 0xb0a7)) = box30328_4_gram101_run0 := by decide +kernel

private theorem box30328_4_gram101_run : box30328_4_gram100_left.bind (run row30328Orientation.signs 1 0xb0a7) = box30328_4_gram101_run0 :=
  box30328_4_gram101_run0_eq

private def box30328_4_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram101_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram101_left : Option (Grid 12) := box30328_4_gram101_leftRows.map Grid.ofRows
private theorem box30328_4_gram101_left_eq : splitChild? row30328Orientation.signs box30328_4_gram101_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram101_left := by decide +kernel

private def box30328_4_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram101_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram101_right : Option (Grid 12) := box30328_4_gram101_rightRows.map Grid.ofRows
private theorem box30328_4_gram101_right_eq : splitChild? row30328Orientation.signs box30328_4_gram101_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram101_right := by decide +kernel

private def box30328_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram101_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram102_run0 : Option (Grid 12) := box30328_4_gram102_run0Rows.map Grid.ofRows
private theorem box30328_4_gram102_run0_eq : (box30328_4_gram101_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_4_gram102_run0 := by decide +kernel

private theorem box30328_4_gram102_run : box30328_4_gram101_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_4_gram102_run0 :=
  box30328_4_gram102_run0_eq

def box30328_4_gram102 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_4_gram102_checked : box30328_4_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram102_run (by decide +kernel)

private def box30328_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram101_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_4_gram103_run0 : Option (Grid 12) := box30328_4_gram103_run0Rows.map Grid.ofRows
private theorem box30328_4_gram103_run0_eq : (box30328_4_gram101_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75)) = box30328_4_gram103_run0 := by decide +kernel

private theorem box30328_4_gram103_run : box30328_4_gram101_right.bind (run row30328Orientation.signs 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75) = box30328_4_gram103_run0 :=
  box30328_4_gram103_run0_eq

def box30328_4_gram103 : Tree 12 := .close 14 0xa0727251a05172a07150a1207120a0b7b0a772b5a0b5b2a571a5ba75
private theorem box30328_4_gram103_checked : box30328_4_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram103_run (by decide +kernel)

def box30328_4_gram101 : Tree 12 := .split 1 0xb0a7 5 7 (-136189205807270) box30328_4_gram102 box30328_4_gram103
private theorem box30328_4_gram101_checked : box30328_4_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram101_run box30328_4_gram101_left_eq box30328_4_gram101_right_eq box30328_4_gram102_checked box30328_4_gram103_checked

private def box30328_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram100_right.bind (run row30328Orientation.signs 3 0x7120a0737230))).map Grid.toRows)
private def box30328_4_gram104_run0 : Option (Grid 12) := box30328_4_gram104_run0Rows.map Grid.ofRows
private theorem box30328_4_gram104_run0_eq : (box30328_4_gram100_right.bind (run row30328Orientation.signs 3 0x7120a0737230)) = box30328_4_gram104_run0 := by decide +kernel

private theorem box30328_4_gram104_run : box30328_4_gram100_right.bind (run row30328Orientation.signs 3 0x7120a0737230) = box30328_4_gram104_run0 :=
  box30328_4_gram104_run0_eq

private def box30328_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram104_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram104_left : Option (Grid 12) := box30328_4_gram104_leftRows.map Grid.ofRows
private theorem box30328_4_gram104_left_eq : splitChild? row30328Orientation.signs box30328_4_gram104_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram104_left := by decide +kernel

private def box30328_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram104_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram104_right : Option (Grid 12) := box30328_4_gram104_rightRows.map Grid.ofRows
private theorem box30328_4_gram104_right_eq : splitChild? row30328Orientation.signs box30328_4_gram104_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram104_right := by decide +kernel

private def box30328_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram104_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram105_run0 : Option (Grid 12) := box30328_4_gram105_run0Rows.map Grid.ofRows
private theorem box30328_4_gram105_run0_eq : (box30328_4_gram104_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_4_gram105_run0 := by decide +kernel

private theorem box30328_4_gram105_run : box30328_4_gram104_left.bind (run row30328Orientation.signs 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_4_gram105_run0 :=
  box30328_4_gram105_run0_eq

def box30328_4_gram105 : Tree 12 := .close 14 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75
private theorem box30328_4_gram105_checked : box30328_4_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram105_run (by decide +kernel)

private def box30328_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram104_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75))).map Grid.toRows)
private def box30328_4_gram106_run0 : Option (Grid 12) := box30328_4_gram106_run0Rows.map Grid.ofRows
private theorem box30328_4_gram106_run0_eq : (box30328_4_gram104_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75)) = box30328_4_gram106_run0 := by decide +kernel

private theorem box30328_4_gram106_run : box30328_4_gram104_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75) = box30328_4_gram106_run0 :=
  box30328_4_gram106_run0_eq

def box30328_4_gram106 : Tree 12 := .close 9 0xb0a7b075b052a051b210a1b7b0a771a5ba75
private theorem box30328_4_gram106_checked : box30328_4_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram106_run (by decide +kernel)

def box30328_4_gram104 : Tree 12 := .split 3 0x7120a0737230 5 7 (-136189205807270) box30328_4_gram105 box30328_4_gram106
private theorem box30328_4_gram104_checked : box30328_4_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram104_run box30328_4_gram104_left_eq box30328_4_gram104_right_eq box30328_4_gram105_checked box30328_4_gram106_checked

def box30328_4_gram100 : Tree 12 := .split 3 0xb052a0512150 0 7 (86612758542120) box30328_4_gram101 box30328_4_gram104
private theorem box30328_4_gram100_checked : box30328_4_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram99_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram100_run box30328_4_gram100_left_eq box30328_4_gram100_right_eq box30328_4_gram101_checked box30328_4_gram104_checked

private def box30328_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram99_right.bind (run row30328Orientation.signs 6 0xa0516120a152b052b2512150))).map Grid.toRows)
private def box30328_4_gram107_run0 : Option (Grid 12) := box30328_4_gram107_run0Rows.map Grid.ofRows
private theorem box30328_4_gram107_run0_eq : (box30328_4_gram99_right.bind (run row30328Orientation.signs 6 0xa0516120a152b052b2512150)) = box30328_4_gram107_run0 := by decide +kernel

private theorem box30328_4_gram107_run : box30328_4_gram99_right.bind (run row30328Orientation.signs 6 0xa0516120a152b052b2512150) = box30328_4_gram107_run0 :=
  box30328_4_gram107_run0_eq

private def box30328_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram107_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram107_left : Option (Grid 12) := box30328_4_gram107_leftRows.map Grid.ofRows
private theorem box30328_4_gram107_left_eq : splitChild? row30328Orientation.signs box30328_4_gram107_run0 0 0 0 7 (86612758542120) false = box30328_4_gram107_left := by decide +kernel

private def box30328_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram107_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram107_right : Option (Grid 12) := box30328_4_gram107_rightRows.map Grid.ofRows
private theorem box30328_4_gram107_right_eq : splitChild? row30328Orientation.signs box30328_4_gram107_run0 0 0 0 7 (86612758542120) true = box30328_4_gram107_right := by decide +kernel

private theorem box30328_4_gram108_run : box30328_4_gram107_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram107_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram107_left

private def box30328_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram107_left 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram108_left : Option (Grid 12) := box30328_4_gram108_leftRows.map Grid.ofRows
private theorem box30328_4_gram108_left_eq : splitChild? row30328Orientation.signs box30328_4_gram107_left 0 0 5 7 (-136189205807270) false = box30328_4_gram108_left := by decide +kernel

private def box30328_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram107_left 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram108_right : Option (Grid 12) := box30328_4_gram108_rightRows.map Grid.ofRows
private theorem box30328_4_gram108_right_eq : splitChild? row30328Orientation.signs box30328_4_gram107_left 0 0 5 7 (-136189205807270) true = box30328_4_gram108_right := by decide +kernel

private def box30328_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram108_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5b275a075a072b271a0517210a1b771a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram109_run0 : Option (Grid 12) := box30328_4_gram109_run0Rows.map Grid.ofRows
private theorem box30328_4_gram109_run0_eq : (box30328_4_gram108_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5b275a075a072b271a0517210a1b771a5712072b5a1b5b2a5ba75)) = box30328_4_gram109_run0 := by decide +kernel

private theorem box30328_4_gram109_run : box30328_4_gram108_left.bind (run row30328Orientation.signs 16 0x20a7a2b572b5b275a075a072b271a0517210a1b771a5712072b5a1b5b2a5ba75) = box30328_4_gram109_run0 :=
  box30328_4_gram109_run0_eq

def box30328_4_gram109 : Tree 12 := .close 16 0x20a7a2b572b5b275a075a072b271a0517210a1b771a5712072b5a1b5b2a5ba75
private theorem box30328_4_gram109_checked : box30328_4_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram108_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram109_run (by decide +kernel)

private def box30328_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram108_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_4_gram110_run0 : Option (Grid 12) := box30328_4_gram110_run0Rows.map Grid.ofRows
private theorem box30328_4_gram110_run0_eq : (box30328_4_gram108_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75)) = box30328_4_gram110_run0 := by decide +kernel

private theorem box30328_4_gram110_run : box30328_4_gram108_right.bind (run row30328Orientation.signs 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75) = box30328_4_gram110_run0 :=
  box30328_4_gram110_run0_eq

def box30328_4_gram110 : Tree 12 := .close 10 0xb0a7b075b052a051a120b210a0b7b0a7a0b5ba75
private theorem box30328_4_gram110_checked : box30328_4_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram108_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram110_run (by decide +kernel)

def box30328_4_gram108 : Tree 12 := .split 0 0x0 5 7 (-136189205807270) box30328_4_gram109 box30328_4_gram110
private theorem box30328_4_gram108_checked : box30328_4_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram108_run box30328_4_gram108_left_eq box30328_4_gram108_right_eq box30328_4_gram109_checked box30328_4_gram110_checked

private def box30328_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram107_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_4_gram111_run0 : Option (Grid 12) := box30328_4_gram111_run0Rows.map Grid.ofRows
private theorem box30328_4_gram111_run0_eq : (box30328_4_gram107_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_4_gram111_run0 := by decide +kernel

private theorem box30328_4_gram111_run : box30328_4_gram107_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_4_gram111_run0 :=
  box30328_4_gram111_run0_eq

private def box30328_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram111_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram111_left : Option (Grid 12) := box30328_4_gram111_leftRows.map Grid.ofRows
private theorem box30328_4_gram111_left_eq : splitChild? row30328Orientation.signs box30328_4_gram111_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram111_left := by decide +kernel

private def box30328_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram111_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram111_right : Option (Grid 12) := box30328_4_gram111_rightRows.map Grid.ofRows
private theorem box30328_4_gram111_right_eq : splitChild? row30328Orientation.signs box30328_4_gram111_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram111_right := by decide +kernel

private def box30328_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram111_left.bind (run row30328Orientation.signs 32 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5b052b271a051a1b072a0a07272a0a0b571a5b0a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram112_run0 : Option (Grid 12) := box30328_4_gram112_run0Rows.map Grid.ofRows
private theorem box30328_4_gram112_run0_eq : (box30328_4_gram111_left.bind (run row30328Orientation.signs 32 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5b052b271a051a1b072a0a07272a0a0b571a5b0a5b052a051712072b5a1b5b2a5ba75)) = box30328_4_gram112_run0 := by decide +kernel

private def box30328_4_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram112_run0.bind (run row30328Orientation.signs 32 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b0))).map Grid.toRows)
private def box30328_4_gram112_run32 : Option (Grid 12) := box30328_4_gram112_run32Rows.map Grid.ofRows
private theorem box30328_4_gram112_run32_eq : (box30328_4_gram112_run0.bind (run row30328Orientation.signs 32 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b0)) = box30328_4_gram112_run32 := by decide +kernel

private def box30328_4_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram112_run32.bind (run row30328Orientation.signs 18 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a372))).map Grid.toRows)
private def box30328_4_gram112_run64 : Option (Grid 12) := box30328_4_gram112_run64Rows.map Grid.ofRows
private theorem box30328_4_gram112_run64_eq : (box30328_4_gram112_run32.bind (run row30328Orientation.signs 18 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a372)) = box30328_4_gram112_run64 := by decide +kernel

private theorem box30328_4_gram112_run : box30328_4_gram111_left.bind (run row30328Orientation.signs 82 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5b052b271a051a1b072a0a07272a0a0b571a5b0a5b052a051712072b5a1b5b2a5ba75) = box30328_4_gram112_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5b052b271a051a1b072a0a07272a0a0b571a5b0a5b052a051712072b5a1b5b2a5ba75 box30328_4_gram112_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b0 box30328_4_gram112_run32_eq (box30328_4_gram112_run64_eq))

def box30328_4_gram112 : Tree 12 := .close 82 0x806565838673807363726072653272a032a0531063b853b7a2b58675b27587656572a3723172a0726571a051a1b071b061b0b3a072a032a0a0b7b0a772b571a5a3726172b052b271a051a1b071b072a032707120a0b7b0a772b571a5b052b271a051a1b072a07120b0a772b571a5a072b052b271a051a1b072a07120b0a772b571a5b052b271a051a1b072a0a07272a0a0b571a5b0a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_4_gram112_checked : box30328_4_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram111_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram112_run (by decide +kernel)

private def box30328_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram111_right.bind (run row30328Orientation.signs 32 0x8752873272a032a0a37082b6a2b58675b2756572a05182a072a0a120b210a0b7b0a772b5b052a051a1b0b210b0a7a0518230a120a0b7b0523270b2a772a0a0b772b5a0b58073b052b210a8b765a7b0a7a8b587b5ba75))).map Grid.toRows)
private def box30328_4_gram113_run0 : Option (Grid 12) := box30328_4_gram113_run0Rows.map Grid.ofRows
private theorem box30328_4_gram113_run0_eq : (box30328_4_gram111_right.bind (run row30328Orientation.signs 32 0x8752873272a032a0a37082b6a2b58675b2756572a05182a072a0a120b210a0b7b0a772b5b052a051a1b0b210b0a7a0518230a120a0b7b0523270b2a772a0a0b772b5a0b58073b052b210a8b765a7b0a7a8b587b5ba75)) = box30328_4_gram113_run0 := by decide +kernel

private def box30328_4_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram113_run0.bind (run row30328Orientation.signs 11 0x8752873272a032a0a37082b6a2b58675b2756572a051))).map Grid.toRows)
private def box30328_4_gram113_run32 : Option (Grid 12) := box30328_4_gram113_run32Rows.map Grid.ofRows
private theorem box30328_4_gram113_run32_eq : (box30328_4_gram113_run0.bind (run row30328Orientation.signs 11 0x8752873272a032a0a37082b6a2b58675b2756572a051)) = box30328_4_gram113_run32 := by decide +kernel

private theorem box30328_4_gram113_run : box30328_4_gram111_right.bind (run row30328Orientation.signs 43 0x8752873272a032a0a37082b6a2b58675b2756572a05182a072a0a120b210a0b7b0a772b5b052a051a1b0b210b0a7a0518230a120a0b7b0523270b2a772a0a0b772b5a0b58073b052b210a8b765a7b0a7a8b587b5ba75) = box30328_4_gram113_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8752873272a032a0a37082b6a2b58675b2756572a05182a072a0a120b210a0b7b0a772b5b052a051a1b0b210b0a7a0518230a120a0b7b0523270b2a772a0a0b772b5a0b58073b052b210a8b765a7b0a7a8b587b5ba75 box30328_4_gram113_run0_eq (box30328_4_gram113_run32_eq)

def box30328_4_gram113 : Tree 12 := .close 43 0x8752873272a032a0a37082b6a2b58675b2756572a05182a072a0a120b210a0b7b0a772b5b052a051a1b0b210b0a7a0518230a120a0b7b0523270b2a772a0a0b772b5a0b58073b052b210a8b765a7b0a7a8b587b5ba75
private theorem box30328_4_gram113_checked : box30328_4_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram111_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram113_run (by decide +kernel)

def box30328_4_gram111 : Tree 12 := .split 1 0xa073 5 7 (-136189205807270) box30328_4_gram112 box30328_4_gram113
private theorem box30328_4_gram111_checked : box30328_4_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram111_run box30328_4_gram111_left_eq box30328_4_gram111_right_eq box30328_4_gram112_checked box30328_4_gram113_checked

def box30328_4_gram107 : Tree 12 := .split 6 0xa0516120a152b052b2512150 0 7 (86612758542120) box30328_4_gram108 box30328_4_gram111
private theorem box30328_4_gram107_checked : box30328_4_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram99_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram107_run box30328_4_gram107_left_eq box30328_4_gram107_right_eq box30328_4_gram108_checked box30328_4_gram111_checked

def box30328_4_gram99 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (133852244287610) box30328_4_gram100 box30328_4_gram107
theorem box30328_4_gram99_checked : box30328_4_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram99_run box30328_4_gram99_left_eq box30328_4_gram99_right_eq box30328_4_gram100_checked box30328_4_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
