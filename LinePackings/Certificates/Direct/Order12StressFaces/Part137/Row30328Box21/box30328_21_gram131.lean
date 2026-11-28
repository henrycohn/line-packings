module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram77_right.bind (run row30328Orientation.signs 2 0x65a771b5))).map Grid.toRows)
private def box30328_21_gram131_run0 : Option (Grid 12) := box30328_21_gram131_run0Rows.map Grid.ofRows
private theorem box30328_21_gram131_run0_eq : (box30328_21_gram77_right.bind (run row30328Orientation.signs 2 0x65a771b5)) = box30328_21_gram131_run0 := by decide +kernel

private theorem box30328_21_gram131_run : box30328_21_gram77_right.bind (run row30328Orientation.signs 2 0x65a771b5) = box30328_21_gram131_run0 :=
  box30328_21_gram131_run0_eq

private def box30328_21_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram131_run0 0 0 0 5 (70675871172963) false).map Grid.toRows)
private def box30328_21_gram131_left : Option (Grid 12) := box30328_21_gram131_leftRows.map Grid.ofRows
private theorem box30328_21_gram131_left_eq : splitChild? row30328Orientation.signs box30328_21_gram131_run0 0 0 0 5 (70675871172963) false = box30328_21_gram131_left := by decide +kernel

private def box30328_21_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram131_run0 0 0 0 5 (70675871172963) true).map Grid.toRows)
private def box30328_21_gram131_right : Option (Grid 12) := box30328_21_gram131_rightRows.map Grid.ofRows
private theorem box30328_21_gram131_right_eq : splitChild? row30328Orientation.signs box30328_21_gram131_run0 0 0 0 5 (70675871172963) true = box30328_21_gram131_right := by decide +kernel

private def box30328_21_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram131_left.bind (run row30328Orientation.signs 11 0x52101052205150212150502121505021215050212150))).map Grid.toRows)
private def box30328_21_gram132_run0 : Option (Grid 12) := box30328_21_gram132_run0Rows.map Grid.ofRows
private theorem box30328_21_gram132_run0_eq : (box30328_21_gram131_left.bind (run row30328Orientation.signs 11 0x52101052205150212150502121505021215050212150)) = box30328_21_gram132_run0 := by decide +kernel

private theorem box30328_21_gram132_run : box30328_21_gram131_left.bind (run row30328Orientation.signs 11 0x52101052205150212150502121505021215050212150) = box30328_21_gram132_run0 :=
  box30328_21_gram132_run0_eq

def box30328_21_gram132 : Tree 12 := .close 11 0x52101052205150212150502121505021215050212150
private theorem box30328_21_gram132_checked : box30328_21_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram132_run (by decide +kernel)

private theorem box30328_21_gram133_run : box30328_21_gram131_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram131_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram131_right

private def box30328_21_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram131_right 0 0 0 7 (162126409134170) false).map Grid.toRows)
private def box30328_21_gram133_left : Option (Grid 12) := box30328_21_gram133_leftRows.map Grid.ofRows
private theorem box30328_21_gram133_left_eq : splitChild? row30328Orientation.signs box30328_21_gram131_right 0 0 0 7 (162126409134170) false = box30328_21_gram133_left := by decide +kernel

private def box30328_21_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram131_right 0 0 0 7 (162126409134170) true).map Grid.toRows)
private def box30328_21_gram133_right : Option (Grid 12) := box30328_21_gram133_rightRows.map Grid.ofRows
private theorem box30328_21_gram133_right_eq : splitChild? row30328Orientation.signs box30328_21_gram131_right 0 0 0 7 (162126409134170) true = box30328_21_gram133_right := by decide +kernel

private theorem box30328_21_gram134_run : box30328_21_gram133_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram133_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram133_left

private def box30328_21_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram133_left 0 0 5 7 (-85203249883937) false).map Grid.toRows)
private def box30328_21_gram134_left : Option (Grid 12) := box30328_21_gram134_leftRows.map Grid.ofRows
private theorem box30328_21_gram134_left_eq : splitChild? row30328Orientation.signs box30328_21_gram133_left 0 0 5 7 (-85203249883937) false = box30328_21_gram134_left := by decide +kernel

private def box30328_21_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram133_left 0 0 5 7 (-85203249883937) true).map Grid.toRows)
private def box30328_21_gram134_right : Option (Grid 12) := box30328_21_gram134_rightRows.map Grid.ofRows
private theorem box30328_21_gram134_right_eq : splitChild? row30328Orientation.signs box30328_21_gram133_left 0 0 5 7 (-85203249883937) true = box30328_21_gram134_right := by decide +kernel

private def box30328_21_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram134_left.bind (run row30328Orientation.signs 11 0x60723270b2a672a68073a8b7a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_21_gram135_run0 : Option (Grid 12) := box30328_21_gram135_run0Rows.map Grid.ofRows
private theorem box30328_21_gram135_run0_eq : (box30328_21_gram134_left.bind (run row30328Orientation.signs 11 0x60723270b2a672a68073a8b7a6b765b7b3a787b5ba75)) = box30328_21_gram135_run0 := by decide +kernel

private theorem box30328_21_gram135_run : box30328_21_gram134_left.bind (run row30328Orientation.signs 11 0x60723270b2a672a68073a8b7a6b765b7b3a787b5ba75) = box30328_21_gram135_run0 :=
  box30328_21_gram135_run0_eq

private def box30328_21_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram135_run0 0 0 0 5 (93538505663265) false).map Grid.toRows)
private def box30328_21_gram135_left : Option (Grid 12) := box30328_21_gram135_leftRows.map Grid.ofRows
private theorem box30328_21_gram135_left_eq : splitChild? row30328Orientation.signs box30328_21_gram135_run0 0 0 0 5 (93538505663265) false = box30328_21_gram135_left := by decide +kernel

private def box30328_21_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram135_run0 0 0 0 5 (93538505663265) true).map Grid.toRows)
private def box30328_21_gram135_right : Option (Grid 12) := box30328_21_gram135_rightRows.map Grid.ofRows
private theorem box30328_21_gram135_right_eq : splitChild? row30328Orientation.signs box30328_21_gram135_run0 0 0 0 5 (93538505663265) true = box30328_21_gram135_right := by decide +kernel

private def box30328_21_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram135_left.bind (run row30328Orientation.signs 13 0x8230321082b68073318087508650815031206075807387502150))).map Grid.toRows)
private def box30328_21_gram136_run0 : Option (Grid 12) := box30328_21_gram136_run0Rows.map Grid.ofRows
private theorem box30328_21_gram136_run0_eq : (box30328_21_gram135_left.bind (run row30328Orientation.signs 13 0x8230321082b68073318087508650815031206075807387502150)) = box30328_21_gram136_run0 := by decide +kernel

private theorem box30328_21_gram136_run : box30328_21_gram135_left.bind (run row30328Orientation.signs 13 0x8230321082b68073318087508650815031206075807387502150) = box30328_21_gram136_run0 :=
  box30328_21_gram136_run0_eq

def box30328_21_gram136 : Tree 12 := .close 13 0x8230321082b68073318087508650815031206075807387502150
private theorem box30328_21_gram136_checked : box30328_21_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram136_run (by decide +kernel)

private def box30328_21_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram135_right.bind (run row30328Orientation.signs 4 0x8650b05260522150))).map Grid.toRows)
private def box30328_21_gram137_run0 : Option (Grid 12) := box30328_21_gram137_run0Rows.map Grid.ofRows
private theorem box30328_21_gram137_run0_eq : (box30328_21_gram135_right.bind (run row30328Orientation.signs 4 0x8650b05260522150)) = box30328_21_gram137_run0 := by decide +kernel

private theorem box30328_21_gram137_run : box30328_21_gram135_right.bind (run row30328Orientation.signs 4 0x8650b05260522150) = box30328_21_gram137_run0 :=
  box30328_21_gram137_run0_eq

private def box30328_21_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram137_run0 0 0 0 7 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram137_left : Option (Grid 12) := box30328_21_gram137_leftRows.map Grid.ofRows
private theorem box30328_21_gram137_left_eq : splitChild? row30328Orientation.signs box30328_21_gram137_run0 0 0 0 7 (139263774643868) false = box30328_21_gram137_left := by decide +kernel

private def box30328_21_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram137_run0 0 0 0 7 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram137_right : Option (Grid 12) := box30328_21_gram137_rightRows.map Grid.ofRows
private theorem box30328_21_gram137_right_eq : splitChild? row30328Orientation.signs box30328_21_gram137_run0 0 0 0 7 (139263774643868) true = box30328_21_gram137_right := by decide +kernel

private def box30328_21_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram137_left.bind (run row30328Orientation.signs 10 0x762060b8b0a7a085a87580737251875071507120))).map Grid.toRows)
private def box30328_21_gram138_run0 : Option (Grid 12) := box30328_21_gram138_run0Rows.map Grid.ofRows
private theorem box30328_21_gram138_run0_eq : (box30328_21_gram137_left.bind (run row30328Orientation.signs 10 0x762060b8b0a7a085a87580737251875071507120)) = box30328_21_gram138_run0 := by decide +kernel

private theorem box30328_21_gram138_run : box30328_21_gram137_left.bind (run row30328Orientation.signs 10 0x762060b8b0a7a085a87580737251875071507120) = box30328_21_gram138_run0 :=
  box30328_21_gram138_run0_eq

def box30328_21_gram138 : Tree 12 := .close 10 0x762060b8b0a7a085a87580737251875071507120
private theorem box30328_21_gram138_checked : box30328_21_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram138_run (by decide +kernel)

private def box30328_21_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram137_right.bind (run row30328Orientation.signs 25 0x605353626352605265703250763063b860b853b76587b387867587538730532053a7b0a7a0738073a372a072607232707230))).map Grid.toRows)
private def box30328_21_gram139_run0 : Option (Grid 12) := box30328_21_gram139_run0Rows.map Grid.ofRows
private theorem box30328_21_gram139_run0_eq : (box30328_21_gram137_right.bind (run row30328Orientation.signs 25 0x605353626352605265703250763063b860b853b76587b387867587538730532053a7b0a7a0738073a372a072607232707230)) = box30328_21_gram139_run0 := by decide +kernel

private theorem box30328_21_gram139_run : box30328_21_gram137_right.bind (run row30328Orientation.signs 25 0x605353626352605265703250763063b860b853b76587b387867587538730532053a7b0a7a0738073a372a072607232707230) = box30328_21_gram139_run0 :=
  box30328_21_gram139_run0_eq

def box30328_21_gram139 : Tree 12 := .close 25 0x605353626352605265703250763063b860b853b76587b387867587538730532053a7b0a7a0738073a372a072607232707230
private theorem box30328_21_gram139_checked : box30328_21_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram139_run (by decide +kernel)

def box30328_21_gram137 : Tree 12 := .split 4 0x8650b05260522150 0 7 (139263774643868) box30328_21_gram138 box30328_21_gram139
private theorem box30328_21_gram137_checked : box30328_21_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram137_run box30328_21_gram137_left_eq box30328_21_gram137_right_eq box30328_21_gram138_checked box30328_21_gram139_checked

def box30328_21_gram135 : Tree 12 := .split 11 0x60723270b2a672a68073a8b7a6b765b7b3a787b5ba75 0 5 (93538505663265) box30328_21_gram136 box30328_21_gram137
private theorem box30328_21_gram135_checked : box30328_21_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram135_run box30328_21_gram135_left_eq box30328_21_gram135_right_eq box30328_21_gram136_checked box30328_21_gram137_checked

private def box30328_21_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram134_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_21_gram140_run0 : Option (Grid 12) := box30328_21_gram140_run0Rows.map Grid.ofRows
private theorem box30328_21_gram140_run0_eq : (box30328_21_gram134_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_21_gram140_run0 := by decide +kernel

private theorem box30328_21_gram140_run : box30328_21_gram134_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_21_gram140_run0 :=
  box30328_21_gram140_run0_eq

def box30328_21_gram140 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_21_gram140_checked : box30328_21_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram140_run (by decide +kernel)

def box30328_21_gram134 : Tree 12 := .split 0 0x0 5 7 (-85203249883937) box30328_21_gram135 box30328_21_gram140
private theorem box30328_21_gram134_checked : box30328_21_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram134_run box30328_21_gram134_left_eq box30328_21_gram134_right_eq box30328_21_gram135_checked box30328_21_gram140_checked

private def box30328_21_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram133_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_21_gram141_run0 : Option (Grid 12) := box30328_21_gram141_run0Rows.map Grid.ofRows
private theorem box30328_21_gram141_run0_eq : (box30328_21_gram133_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_21_gram141_run0 := by decide +kernel

private theorem box30328_21_gram141_run : box30328_21_gram133_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_21_gram141_run0 :=
  box30328_21_gram141_run0_eq

def box30328_21_gram141 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_21_gram141_checked : box30328_21_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram141_run (by decide +kernel)

def box30328_21_gram133 : Tree 12 := .split 0 0x0 0 7 (162126409134170) box30328_21_gram134 box30328_21_gram141
private theorem box30328_21_gram133_checked : box30328_21_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram131_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram133_run box30328_21_gram133_left_eq box30328_21_gram133_right_eq box30328_21_gram134_checked box30328_21_gram141_checked

def box30328_21_gram131 : Tree 12 := .split 2 0x65a771b5 0 5 (70675871172963) box30328_21_gram132 box30328_21_gram133
theorem box30328_21_gram131_checked : box30328_21_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram131_run box30328_21_gram131_left_eq box30328_21_gram131_right_eq box30328_21_gram132_checked box30328_21_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
