module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram714_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_24_gram744_run0 : Option (Grid 12) := box12112_24_gram744_run0Rows.map Grid.ofRows
private theorem box12112_24_gram744_run0_eq : (box12112_24_gram714_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_24_gram744_run0 := by decide +kernel

private theorem box12112_24_gram744_run : box12112_24_gram714_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_24_gram744_run0 :=
  box12112_24_gram744_run0_eq

private def box12112_24_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram744_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram744_left : Option (Grid 12) := box12112_24_gram744_leftRows.map Grid.ofRows
private theorem box12112_24_gram744_left_eq : splitChild? row12112Orientation.signs box12112_24_gram744_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram744_left := by decide +kernel

private def box12112_24_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram744_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram744_right : Option (Grid 12) := box12112_24_gram744_rightRows.map Grid.ofRows
private theorem box12112_24_gram744_right_eq : splitChild? row12112Orientation.signs box12112_24_gram744_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram744_right := by decide +kernel

private def box12112_24_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram744_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_24_gram745_run0 : Option (Grid 12) := box12112_24_gram745_run0Rows.map Grid.ofRows
private theorem box12112_24_gram745_run0_eq : (box12112_24_gram744_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_24_gram745_run0 := by decide +kernel

private theorem box12112_24_gram745_run : box12112_24_gram744_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_24_gram745_run0 :=
  box12112_24_gram745_run0_eq

private def box12112_24_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram745_run0 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram745_left : Option (Grid 12) := box12112_24_gram745_leftRows.map Grid.ofRows
private theorem box12112_24_gram745_left_eq : splitChild? row12112Orientation.signs box12112_24_gram745_run0 0 0 2 3 (64986229860836) false = box12112_24_gram745_left := by decide +kernel

private def box12112_24_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram745_run0 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram745_right : Option (Grid 12) := box12112_24_gram745_rightRows.map Grid.ofRows
private theorem box12112_24_gram745_right_eq : splitChild? row12112Orientation.signs box12112_24_gram745_run0 0 0 2 3 (64986229860836) true = box12112_24_gram745_right := by decide +kernel

private def box12112_24_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram745_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3727285927175217285b2637521728371838152813251322130))).map Grid.toRows)
private def box12112_24_gram746_run0 : Option (Grid 12) := box12112_24_gram746_run0Rows.map Grid.ofRows
private theorem box12112_24_gram746_run0_eq : (box12112_24_gram745_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3727285927175217285b2637521728371838152813251322130)) = box12112_24_gram746_run0 := by decide +kernel

private theorem box12112_24_gram746_run : box12112_24_gram745_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3727285927175217285b2637521728371838152813251322130) = box12112_24_gram746_run0 :=
  box12112_24_gram746_run0_eq

private def box12112_24_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram746_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram746_left : Option (Grid 12) := box12112_24_gram746_leftRows.map Grid.ofRows
private theorem box12112_24_gram746_left_eq : splitChild? row12112Orientation.signs box12112_24_gram746_run0 0 0 3 6 (54727129396237) false = box12112_24_gram746_left := by decide +kernel

private def box12112_24_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram746_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram746_right : Option (Grid 12) := box12112_24_gram746_rightRows.map Grid.ofRows
private theorem box12112_24_gram746_right_eq : splitChild? row12112Orientation.signs box12112_24_gram746_run0 0 0 3 6 (54727129396237) true = box12112_24_gram746_right := by decide +kernel

private def box12112_24_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram746_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132))).map Grid.toRows)
private def box12112_24_gram747_run0 : Option (Grid 12) := box12112_24_gram747_run0Rows.map Grid.ofRows
private theorem box12112_24_gram747_run0_eq : (box12112_24_gram746_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132)) = box12112_24_gram747_run0 := by decide +kernel

private theorem box12112_24_gram747_run : box12112_24_gram746_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132) = box12112_24_gram747_run0 :=
  box12112_24_gram747_run0_eq

def box12112_24_gram747 : Tree 12 := .close 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132
private theorem box12112_24_gram747_checked : box12112_24_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram746_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram747_run (by decide +kernel)

private def box12112_24_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram746_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram748_run0 : Option (Grid 12) := box12112_24_gram748_run0Rows.map Grid.ofRows
private theorem box12112_24_gram748_run0_eq : (box12112_24_gram746_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram748_run0 := by decide +kernel

private theorem box12112_24_gram748_run : box12112_24_gram746_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram748_run0 :=
  box12112_24_gram748_run0_eq

private def box12112_24_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram748_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram748_left : Option (Grid 12) := box12112_24_gram748_leftRows.map Grid.ofRows
private theorem box12112_24_gram748_left_eq : splitChild? row12112Orientation.signs box12112_24_gram748_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram748_left := by decide +kernel

private def box12112_24_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram748_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram748_right : Option (Grid 12) := box12112_24_gram748_rightRows.map Grid.ofRows
private theorem box12112_24_gram748_right_eq : splitChild? row12112Orientation.signs box12112_24_gram748_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram748_right := by decide +kernel

private def box12112_24_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram748_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram749_run0 : Option (Grid 12) := box12112_24_gram749_run0Rows.map Grid.ofRows
private theorem box12112_24_gram749_run0_eq : (box12112_24_gram748_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram749_run0 := by decide +kernel

private theorem box12112_24_gram749_run : box12112_24_gram748_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram749_run0 :=
  box12112_24_gram749_run0_eq

def box12112_24_gram749 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram749_checked : box12112_24_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram748_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram749_run (by decide +kernel)

private def box12112_24_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram748_right.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5a1949183a1528152b132a2b151bab1a5b563b263b372a152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b3729362b1329271a194b263b372917271327285b263))).map Grid.toRows)
private def box12112_24_gram750_run0 : Option (Grid 12) := box12112_24_gram750_run0Rows.map Grid.ofRows
private theorem box12112_24_gram750_run0_eq : (box12112_24_gram748_right.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5a1949183a1528152b132a2b151bab1a5b563b263b372a152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b3729362b1329271a194b263b372917271327285b263)) = box12112_24_gram750_run0 := by decide +kernel

private def box12112_24_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram750_run0.bind (run row12112Orientation.signs 8 0x51baa1b5b1a5a1949183a1528152b132))).map Grid.toRows)
private def box12112_24_gram750_run32 : Option (Grid 12) := box12112_24_gram750_run32Rows.map Grid.ofRows
private theorem box12112_24_gram750_run32_eq : (box12112_24_gram750_run0.bind (run row12112Orientation.signs 8 0x51baa1b5b1a5a1949183a1528152b132)) = box12112_24_gram750_run32 := by decide +kernel

private theorem box12112_24_gram750_run : box12112_24_gram748_right.bind (run row12112Orientation.signs 40 0x51baa1b5b1a5a1949183a1528152b132a2b151bab1a5b563b263b372a152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b3729362b1329271a194b263b372917271327285b263) = box12112_24_gram750_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b5b1a5a1949183a1528152b132a2b151bab1a5b563b263b372a152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b3729362b1329271a194b263b372917271327285b263 box12112_24_gram750_run0_eq (box12112_24_gram750_run32_eq)

def box12112_24_gram750 : Tree 12 := .close 40 0x51baa1b5b1a5a1949183a1528152b132a2b151bab1a5b563b263b372a152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b1a5b563b263b3729362b1329271a194b263b372917271327285b263
private theorem box12112_24_gram750_checked : box12112_24_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram748_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram750_run (by decide +kernel)

def box12112_24_gram748 : Tree 12 := .split 1 0x6532 2 8 (-151587809946826) box12112_24_gram749 box12112_24_gram750
private theorem box12112_24_gram748_checked : box12112_24_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram748_run box12112_24_gram748_left_eq box12112_24_gram748_right_eq box12112_24_gram749_checked box12112_24_gram750_checked

def box12112_24_gram746 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b3727285927175217285b2637521728371838152813251322130 3 6 (54727129396237) box12112_24_gram747 box12112_24_gram748
private theorem box12112_24_gram746_checked : box12112_24_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram746_run box12112_24_gram746_left_eq box12112_24_gram746_right_eq box12112_24_gram747_checked box12112_24_gram748_checked

private def box12112_24_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram745_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram751_run0 : Option (Grid 12) := box12112_24_gram751_run0Rows.map Grid.ofRows
private theorem box12112_24_gram751_run0_eq : (box12112_24_gram745_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram751_run0 := by decide +kernel

private theorem box12112_24_gram751_run : box12112_24_gram745_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram751_run0 :=
  box12112_24_gram751_run0_eq

def box12112_24_gram751 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram751_checked : box12112_24_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram745_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram751_run (by decide +kernel)

def box12112_24_gram745 : Tree 12 := .split 1 0xb162 2 3 (64986229860836) box12112_24_gram746 box12112_24_gram751
private theorem box12112_24_gram745_checked : box12112_24_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram744_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram745_run box12112_24_gram745_left_eq box12112_24_gram745_right_eq box12112_24_gram746_checked box12112_24_gram751_checked

private def box12112_24_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram744_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_24_gram752_run0 : Option (Grid 12) := box12112_24_gram752_run0Rows.map Grid.ofRows
private theorem box12112_24_gram752_run0_eq : (box12112_24_gram744_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_24_gram752_run0 := by decide +kernel

private theorem box12112_24_gram752_run : box12112_24_gram744_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_24_gram752_run0 :=
  box12112_24_gram752_run0_eq

private def box12112_24_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram752_run0 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram752_left : Option (Grid 12) := box12112_24_gram752_leftRows.map Grid.ofRows
private theorem box12112_24_gram752_left_eq : splitChild? row12112Orientation.signs box12112_24_gram752_run0 0 0 2 3 (64986229860836) false = box12112_24_gram752_left := by decide +kernel

private def box12112_24_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram752_run0 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram752_right : Option (Grid 12) := box12112_24_gram752_rightRows.map Grid.ofRows
private theorem box12112_24_gram752_right_eq : splitChild? row12112Orientation.signs box12112_24_gram752_run0 0 0 2 3 (64986229860836) true = box12112_24_gram752_right := by decide +kernel

private def box12112_24_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram752_left.bind (run row12112Orientation.signs 4 0xb162513292712130))).map Grid.toRows)
private def box12112_24_gram753_run0 : Option (Grid 12) := box12112_24_gram753_run0Rows.map Grid.ofRows
private theorem box12112_24_gram753_run0_eq : (box12112_24_gram752_left.bind (run row12112Orientation.signs 4 0xb162513292712130)) = box12112_24_gram753_run0 := by decide +kernel

private theorem box12112_24_gram753_run : box12112_24_gram752_left.bind (run row12112Orientation.signs 4 0xb162513292712130) = box12112_24_gram753_run0 :=
  box12112_24_gram753_run0_eq

private def box12112_24_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram753_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram753_left : Option (Grid 12) := box12112_24_gram753_leftRows.map Grid.ofRows
private theorem box12112_24_gram753_left_eq : splitChild? row12112Orientation.signs box12112_24_gram753_run0 0 0 3 6 (54727129396237) false = box12112_24_gram753_left := by decide +kernel

private def box12112_24_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram753_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram753_right : Option (Grid 12) := box12112_24_gram753_rightRows.map Grid.ofRows
private theorem box12112_24_gram753_right_eq : splitChild? row12112Orientation.signs box12112_24_gram753_run0 0 0 3 6 (54727129396237) true = box12112_24_gram753_right := by decide +kernel

private def box12112_24_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram753_left.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b3727285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_24_gram754_run0 : Option (Grid 12) := box12112_24_gram754_run0Rows.map Grid.ofRows
private theorem box12112_24_gram754_run0_eq : (box12112_24_gram753_left.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b3727285a19476837563b263916265326132)) = box12112_24_gram754_run0 := by decide +kernel

private theorem box12112_24_gram754_run : box12112_24_gram753_left.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b3727285a19476837563b263916265326132) = box12112_24_gram754_run0 :=
  box12112_24_gram754_run0_eq

private def box12112_24_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram754_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram754_left : Option (Grid 12) := box12112_24_gram754_leftRows.map Grid.ofRows
private theorem box12112_24_gram754_left_eq : splitChild? row12112Orientation.signs box12112_24_gram754_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram754_left := by decide +kernel

private def box12112_24_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram754_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram754_right : Option (Grid 12) := box12112_24_gram754_rightRows.map Grid.ofRows
private theorem box12112_24_gram754_right_eq : splitChild? row12112Orientation.signs box12112_24_gram754_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram754_right := by decide +kernel

private def box12112_24_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram754_left.bind (run row12112Orientation.signs 13 0xb263b372b263b3727285b263b372752172857132752172857283))).map Grid.toRows)
private def box12112_24_gram755_run0 : Option (Grid 12) := box12112_24_gram755_run0Rows.map Grid.ofRows
private theorem box12112_24_gram755_run0_eq : (box12112_24_gram754_left.bind (run row12112Orientation.signs 13 0xb263b372b263b3727285b263b372752172857132752172857283)) = box12112_24_gram755_run0 := by decide +kernel

private theorem box12112_24_gram755_run : box12112_24_gram754_left.bind (run row12112Orientation.signs 13 0xb263b372b263b3727285b263b372752172857132752172857283) = box12112_24_gram755_run0 :=
  box12112_24_gram755_run0_eq

private def box12112_24_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram755_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram755_left : Option (Grid 12) := box12112_24_gram755_leftRows.map Grid.ofRows
private theorem box12112_24_gram755_left_eq : splitChild? row12112Orientation.signs box12112_24_gram755_run0 0 0 2 3 (58586551798106) false = box12112_24_gram755_left := by decide +kernel

private def box12112_24_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram755_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram755_right : Option (Grid 12) := box12112_24_gram755_rightRows.map Grid.ofRows
private theorem box12112_24_gram755_right_eq : splitChild? row12112Orientation.signs box12112_24_gram755_run0 0 0 2 3 (58586551798106) true = box12112_24_gram755_right := by decide +kernel

private def box12112_24_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram755_left.bind (run row12112Orientation.signs 19 0xb73272b13251b32151bab1a5a1947283b563b263b37291626532b13271326132513292712130))).map Grid.toRows)
private def box12112_24_gram756_run0 : Option (Grid 12) := box12112_24_gram756_run0Rows.map Grid.ofRows
private theorem box12112_24_gram756_run0_eq : (box12112_24_gram755_left.bind (run row12112Orientation.signs 19 0xb73272b13251b32151bab1a5a1947283b563b263b37291626532b13271326132513292712130)) = box12112_24_gram756_run0 := by decide +kernel

private theorem box12112_24_gram756_run : box12112_24_gram755_left.bind (run row12112Orientation.signs 19 0xb73272b13251b32151bab1a5a1947283b563b263b37291626532b13271326132513292712130) = box12112_24_gram756_run0 :=
  box12112_24_gram756_run0_eq

def box12112_24_gram756 : Tree 12 := .close 19 0xb73272b13251b32151bab1a5a1947283b563b263b37291626532b13271326132513292712130
private theorem box12112_24_gram756_checked : box12112_24_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram755_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram756_run (by decide +kernel)

private def box12112_24_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram755_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130))).map Grid.toRows)
private def box12112_24_gram757_run0 : Option (Grid 12) := box12112_24_gram757_run0Rows.map Grid.ofRows
private theorem box12112_24_gram757_run0_eq : (box12112_24_gram755_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130)) = box12112_24_gram757_run0 := by decide +kernel

private theorem box12112_24_gram757_run : box12112_24_gram755_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130) = box12112_24_gram757_run0 :=
  box12112_24_gram757_run0_eq

def box12112_24_gram757 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5a1949183b5639362b132813251322130
private theorem box12112_24_gram757_checked : box12112_24_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram755_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram757_run (by decide +kernel)

def box12112_24_gram755 : Tree 12 := .split 13 0xb263b372b263b3727285b263b372752172857132752172857283 2 3 (58586551798106) box12112_24_gram756 box12112_24_gram757
private theorem box12112_24_gram755_checked : box12112_24_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram754_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram755_run box12112_24_gram755_left_eq box12112_24_gram755_right_eq box12112_24_gram756_checked box12112_24_gram757_checked

private def box12112_24_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram754_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183a1528152b432b132a2b14251431051bab372a152b13240814031a2b8a8b5b863b563b26343b2b37293628132425154969586b2638163b37286326532513242857283b2635382b3728652))).map Grid.toRows)
private def box12112_24_gram758_run0 : Option (Grid 12) := box12112_24_gram758_run0Rows.map Grid.ofRows
private theorem box12112_24_gram758_run0_eq : (box12112_24_gram754_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183a1528152b432b132a2b14251431051bab372a152b13240814031a2b8a8b5b863b563b26343b2b37293628132425154969586b2638163b37286326532513242857283b2635382b3728652)) = box12112_24_gram758_run0 := by decide +kernel

private def box12112_24_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram758_run0.bind (run row12112Orientation.signs 8 0xb1a4a1949183a1528152b432b132a2b1))).map Grid.toRows)
private def box12112_24_gram758_run32 : Option (Grid 12) := box12112_24_gram758_run32Rows.map Grid.ofRows
private theorem box12112_24_gram758_run32_eq : (box12112_24_gram758_run0.bind (run row12112Orientation.signs 8 0xb1a4a1949183a1528152b432b132a2b1)) = box12112_24_gram758_run32 := by decide +kernel

private theorem box12112_24_gram758_run : box12112_24_gram754_right.bind (run row12112Orientation.signs 40 0xb1a4a1949183a1528152b432b132a2b14251431051bab372a152b13240814031a2b8a8b5b863b563b26343b2b37293628132425154969586b2638163b37286326532513242857283b2635382b3728652) = box12112_24_gram758_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a4a1949183a1528152b432b132a2b14251431051bab372a152b13240814031a2b8a8b5b863b563b26343b2b37293628132425154969586b2638163b37286326532513242857283b2635382b3728652 box12112_24_gram758_run0_eq (box12112_24_gram758_run32_eq)

def box12112_24_gram758 : Tree 12 := .close 40 0xb1a4a1949183a1528152b432b132a2b14251431051bab372a152b13240814031a2b8a8b5b863b563b26343b2b37293628132425154969586b2638163b37286326532513242857283b2635382b3728652
private theorem box12112_24_gram758_checked : box12112_24_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram754_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram758_run (by decide +kernel)

def box12112_24_gram754 : Tree 12 := .split 14 0xb263b37272857563b263b3727285a19476837563b263916265326132 2 8 (-128860601135486) box12112_24_gram755 box12112_24_gram758
private theorem box12112_24_gram754_checked : box12112_24_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram753_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram754_run box12112_24_gram754_left_eq box12112_24_gram754_right_eq box12112_24_gram755_checked box12112_24_gram758_checked

private def box12112_24_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram753_right.bind (run row12112Orientation.signs 14 0xb263b372b2637263b3727285a19476837563b2638163916265326132))).map Grid.toRows)
private def box12112_24_gram759_run0 : Option (Grid 12) := box12112_24_gram759_run0Rows.map Grid.ofRows
private theorem box12112_24_gram759_run0_eq : (box12112_24_gram753_right.bind (run row12112Orientation.signs 14 0xb263b372b2637263b3727285a19476837563b2638163916265326132)) = box12112_24_gram759_run0 := by decide +kernel

private theorem box12112_24_gram759_run : box12112_24_gram753_right.bind (run row12112Orientation.signs 14 0xb263b372b2637263b3727285a19476837563b2638163916265326132) = box12112_24_gram759_run0 :=
  box12112_24_gram759_run0_eq

private def box12112_24_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram759_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram759_left : Option (Grid 12) := box12112_24_gram759_leftRows.map Grid.ofRows
private theorem box12112_24_gram759_left_eq : splitChild? row12112Orientation.signs box12112_24_gram759_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram759_left := by decide +kernel

private def box12112_24_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram759_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram759_right : Option (Grid 12) := box12112_24_gram759_rightRows.map Grid.ofRows
private theorem box12112_24_gram759_right_eq : splitChild? row12112Orientation.signs box12112_24_gram759_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram759_right := by decide +kernel

private def box12112_24_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram759_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727521b263b37271327285b2637521b372713272857283))).map Grid.toRows)
private def box12112_24_gram760_run0 : Option (Grid 12) := box12112_24_gram760_run0Rows.map Grid.ofRows
private theorem box12112_24_gram760_run0_eq : (box12112_24_gram759_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727521b263b37271327285b2637521b372713272857283)) = box12112_24_gram760_run0 := by decide +kernel

private theorem box12112_24_gram760_run : box12112_24_gram759_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727521b263b37271327285b2637521b372713272857283) = box12112_24_gram760_run0 :=
  box12112_24_gram760_run0_eq

private def box12112_24_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram760_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram760_left : Option (Grid 12) := box12112_24_gram760_leftRows.map Grid.ofRows
private theorem box12112_24_gram760_left_eq : splitChild? row12112Orientation.signs box12112_24_gram760_run0 0 0 2 3 (58586551798106) false = box12112_24_gram760_left := by decide +kernel

private def box12112_24_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram760_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram760_right : Option (Grid 12) := box12112_24_gram760_rightRows.map Grid.ofRows
private theorem box12112_24_gram760_right_eq : splitChild? row12112Orientation.signs box12112_24_gram760_run0 0 0 2 3 (58586551798106) true = box12112_24_gram760_right := by decide +kernel

private def box12112_24_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram760_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563916265327132613251322130))).map Grid.toRows)
private def box12112_24_gram761_run0 : Option (Grid 12) := box12112_24_gram761_run0Rows.map Grid.ofRows
private theorem box12112_24_gram761_run0_eq : (box12112_24_gram760_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563916265327132613251322130)) = box12112_24_gram761_run0 := by decide +kernel

private theorem box12112_24_gram761_run : box12112_24_gram760_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563916265327132613251322130) = box12112_24_gram761_run0 :=
  box12112_24_gram761_run0_eq

def box12112_24_gram761 : Tree 12 := .close 11 0x21b7b1a5a1947283b563916265327132613251322130
private theorem box12112_24_gram761_checked : box12112_24_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram760_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram761_run (by decide +kernel)

private def box12112_24_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram760_right.bind (run row12112Orientation.signs 23 0xb0a2a052b032a2b1a2513251b051a0515031532151bab1a5a194b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_24_gram762_run0 : Option (Grid 12) := box12112_24_gram762_run0Rows.map Grid.ofRows
private theorem box12112_24_gram762_run0_eq : (box12112_24_gram760_right.bind (run row12112Orientation.signs 23 0xb0a2a052b032a2b1a2513251b051a0515031532151bab1a5a194b563b263b37291626532b1326132513292712130)) = box12112_24_gram762_run0 := by decide +kernel

private theorem box12112_24_gram762_run : box12112_24_gram760_right.bind (run row12112Orientation.signs 23 0xb0a2a052b032a2b1a2513251b051a0515031532151bab1a5a194b563b263b37291626532b1326132513292712130) = box12112_24_gram762_run0 :=
  box12112_24_gram762_run0_eq

def box12112_24_gram762 : Tree 12 := .close 23 0xb0a2a052b032a2b1a2513251b051a0515031532151bab1a5a194b563b263b37291626532b1326132513292712130
private theorem box12112_24_gram762_checked : box12112_24_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram760_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram762_run (by decide +kernel)

def box12112_24_gram760 : Tree 12 := .split 16 0xb263b3727285b263b3727521b263b37271327285b2637521b372713272857283 2 3 (58586551798106) box12112_24_gram761 box12112_24_gram762
private theorem box12112_24_gram760_checked : box12112_24_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram759_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram760_run box12112_24_gram760_left_eq box12112_24_gram760_right_eq box12112_24_gram761_checked box12112_24_gram762_checked

private def box12112_24_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram759_right.bind (run row12112Orientation.signs 22 0x825151bab1a5b563b372a152b1328132a2b1b1a58173b563b263b372b1726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_24_gram763_run0 : Option (Grid 12) := box12112_24_gram763_run0Rows.map Grid.ofRows
private theorem box12112_24_gram763_run0_eq : (box12112_24_gram759_right.bind (run row12112Orientation.signs 22 0x825151bab1a5b563b372a152b1328132a2b1b1a58173b563b263b372b1726532713251327283b2635382b372)) = box12112_24_gram763_run0 := by decide +kernel

private theorem box12112_24_gram763_run : box12112_24_gram759_right.bind (run row12112Orientation.signs 22 0x825151bab1a5b563b372a152b1328132a2b1b1a58173b563b263b372b1726532713251327283b2635382b372) = box12112_24_gram763_run0 :=
  box12112_24_gram763_run0_eq

def box12112_24_gram763 : Tree 12 := .close 22 0x825151bab1a5b563b372a152b1328132a2b1b1a58173b563b263b372b1726532713251327283b2635382b372
private theorem box12112_24_gram763_checked : box12112_24_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram763_run (by decide +kernel)

def box12112_24_gram759 : Tree 12 := .split 14 0xb263b372b2637263b3727285a19476837563b2638163916265326132 2 8 (-128860601135486) box12112_24_gram760 box12112_24_gram763
private theorem box12112_24_gram759_checked : box12112_24_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram753_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram759_run box12112_24_gram759_left_eq box12112_24_gram759_right_eq box12112_24_gram760_checked box12112_24_gram763_checked

def box12112_24_gram753 : Tree 12 := .split 4 0xb162513292712130 3 6 (54727129396237) box12112_24_gram754 box12112_24_gram759
private theorem box12112_24_gram753_checked : box12112_24_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram752_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram753_run box12112_24_gram753_left_eq box12112_24_gram753_right_eq box12112_24_gram754_checked box12112_24_gram759_checked

private def box12112_24_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram752_right.bind (run row12112Orientation.signs 7 0x7285752172834253b16251322130))).map Grid.toRows)
private def box12112_24_gram764_run0 : Option (Grid 12) := box12112_24_gram764_run0Rows.map Grid.ofRows
private theorem box12112_24_gram764_run0_eq : (box12112_24_gram752_right.bind (run row12112Orientation.signs 7 0x7285752172834253b16251322130)) = box12112_24_gram764_run0 := by decide +kernel

private theorem box12112_24_gram764_run : box12112_24_gram752_right.bind (run row12112Orientation.signs 7 0x7285752172834253b16251322130) = box12112_24_gram764_run0 :=
  box12112_24_gram764_run0_eq

private def box12112_24_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram764_run0 0 0 3 6 (54727129396237) false).map Grid.toRows)
private def box12112_24_gram764_left : Option (Grid 12) := box12112_24_gram764_leftRows.map Grid.ofRows
private theorem box12112_24_gram764_left_eq : splitChild? row12112Orientation.signs box12112_24_gram764_run0 0 0 3 6 (54727129396237) false = box12112_24_gram764_left := by decide +kernel

private def box12112_24_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram764_run0 0 0 3 6 (54727129396237) true).map Grid.toRows)
private def box12112_24_gram764_right : Option (Grid 12) := box12112_24_gram764_rightRows.map Grid.ofRows
private theorem box12112_24_gram764_right_eq : splitChild? row12112Orientation.signs box12112_24_gram764_run0 0 0 3 6 (54727129396237) true = box12112_24_gram764_right := by decide +kernel

private def box12112_24_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram764_left.bind (run row12112Orientation.signs 8 0xb263b3724210b2639362927165326032))).map Grid.toRows)
private def box12112_24_gram765_run0 : Option (Grid 12) := box12112_24_gram765_run0Rows.map Grid.ofRows
private theorem box12112_24_gram765_run0_eq : (box12112_24_gram764_left.bind (run row12112Orientation.signs 8 0xb263b3724210b2639362927165326032)) = box12112_24_gram765_run0 := by decide +kernel

private theorem box12112_24_gram765_run : box12112_24_gram764_left.bind (run row12112Orientation.signs 8 0xb263b3724210b2639362927165326032) = box12112_24_gram765_run0 :=
  box12112_24_gram765_run0_eq

private def box12112_24_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram765_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram765_left : Option (Grid 12) := box12112_24_gram765_leftRows.map Grid.ofRows
private theorem box12112_24_gram765_left_eq : splitChild? row12112Orientation.signs box12112_24_gram765_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram765_left := by decide +kernel

private def box12112_24_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram765_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram765_right : Option (Grid 12) := box12112_24_gram765_rightRows.map Grid.ofRows
private theorem box12112_24_gram765_right_eq : splitChild? row12112Orientation.signs box12112_24_gram765_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram765_right := by decide +kernel

private def box12112_24_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram765_left.bind (run row12112Orientation.signs 31 0xb24142636453b4324251432154ba4296b563b263b372b172b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132))).map Grid.toRows)
private def box12112_24_gram766_run0 : Option (Grid 12) := box12112_24_gram766_run0Rows.map Grid.ofRows
private theorem box12112_24_gram766_run0_eq : (box12112_24_gram765_left.bind (run row12112Orientation.signs 31 0xb24142636453b4324251432154ba4296b563b263b372b172b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132)) = box12112_24_gram766_run0 := by decide +kernel

private theorem box12112_24_gram766_run : box12112_24_gram765_left.bind (run row12112Orientation.signs 31 0xb24142636453b4324251432154ba4296b563b263b372b172b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132) = box12112_24_gram766_run0 :=
  box12112_24_gram766_run0_eq

def box12112_24_gram766 : Tree 12 := .close 31 0xb24142636453b4324251432154ba4296b563b263b372b172b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132
private theorem box12112_24_gram766_checked : box12112_24_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram765_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram766_run (by decide +kernel)

private def box12112_24_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram765_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372728575217183b263b37281528132))).map Grid.toRows)
private def box12112_24_gram767_run0 : Option (Grid 12) := box12112_24_gram767_run0Rows.map Grid.ofRows
private theorem box12112_24_gram767_run0_eq : (box12112_24_gram765_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372728575217183b263b37281528132)) = box12112_24_gram767_run0 := by decide +kernel

private theorem box12112_24_gram767_run : box12112_24_gram765_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372728575217183b263b37281528132) = box12112_24_gram767_run0 :=
  box12112_24_gram767_run0_eq

private def box12112_24_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram767_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram767_left : Option (Grid 12) := box12112_24_gram767_leftRows.map Grid.ofRows
private theorem box12112_24_gram767_left_eq : splitChild? row12112Orientation.signs box12112_24_gram767_run0 0 0 2 3 (71385907923566) false = box12112_24_gram767_left := by decide +kernel

private def box12112_24_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram767_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram767_right : Option (Grid 12) := box12112_24_gram767_rightRows.map Grid.ofRows
private theorem box12112_24_gram767_right_eq : splitChild? row12112Orientation.signs box12112_24_gram767_run0 0 0 2 3 (71385907923566) true = box12112_24_gram767_right := by decide +kernel

private def box12112_24_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram767_left.bind (run row12112Orientation.signs 32 0x42b14251b42151ba549642a5b1a5a1949183b563b263a9829582b372b1729362a1527132a2b192715461a251b321b1a5a194728391837183b563b263b372b172936281526532b13281327132613251322130))).map Grid.toRows)
private def box12112_24_gram768_run0 : Option (Grid 12) := box12112_24_gram768_run0Rows.map Grid.ofRows
private theorem box12112_24_gram768_run0_eq : (box12112_24_gram767_left.bind (run row12112Orientation.signs 32 0x42b14251b42151ba549642a5b1a5a1949183b563b263a9829582b372b1729362a1527132a2b192715461a251b321b1a5a194728391837183b563b263b372b172936281526532b13281327132613251322130)) = box12112_24_gram768_run0 := by decide +kernel

private def box12112_24_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram768_run0.bind (run row12112Orientation.signs 9 0x42b14251b42151ba549642a5b1a5a1949183))).map Grid.toRows)
private def box12112_24_gram768_run32 : Option (Grid 12) := box12112_24_gram768_run32Rows.map Grid.ofRows
private theorem box12112_24_gram768_run32_eq : (box12112_24_gram768_run0.bind (run row12112Orientation.signs 9 0x42b14251b42151ba549642a5b1a5a1949183)) = box12112_24_gram768_run32 := by decide +kernel

private theorem box12112_24_gram768_run : box12112_24_gram767_left.bind (run row12112Orientation.signs 41 0x42b14251b42151ba549642a5b1a5a1949183b563b263a9829582b372b1729362a1527132a2b192715461a251b321b1a5a194728391837183b563b263b372b172936281526532b13281327132613251322130) = box12112_24_gram768_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x42b14251b42151ba549642a5b1a5a1949183b563b263a9829582b372b1729362a1527132a2b192715461a251b321b1a5a194728391837183b563b263b372b172936281526532b13281327132613251322130 box12112_24_gram768_run0_eq (box12112_24_gram768_run32_eq)

def box12112_24_gram768 : Tree 12 := .close 41 0x42b14251b42151ba549642a5b1a5a1949183b563b263a9829582b372b1729362a1527132a2b192715461a251b321b1a5a194728391837183b563b263b372b172936281526532b13281327132613251322130
private theorem box12112_24_gram768_checked : box12112_24_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram768_run (by decide +kernel)

private def box12112_24_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram767_right.bind (run row12112Orientation.signs 27 0xb241b4214296b263b372b172b43264514351425154bab43243914210728391837183b563b2634253b372936281326132513292712130))).map Grid.toRows)
private def box12112_24_gram769_run0 : Option (Grid 12) := box12112_24_gram769_run0Rows.map Grid.ofRows
private theorem box12112_24_gram769_run0_eq : (box12112_24_gram767_right.bind (run row12112Orientation.signs 27 0xb241b4214296b263b372b172b43264514351425154bab43243914210728391837183b563b2634253b372936281326132513292712130)) = box12112_24_gram769_run0 := by decide +kernel

private theorem box12112_24_gram769_run : box12112_24_gram767_right.bind (run row12112Orientation.signs 27 0xb241b4214296b263b372b172b43264514351425154bab43243914210728391837183b563b2634253b372936281326132513292712130) = box12112_24_gram769_run0 :=
  box12112_24_gram769_run0_eq

def box12112_24_gram769 : Tree 12 := .close 27 0xb241b4214296b263b372b172b43264514351425154bab43243914210728391837183b563b2634253b372936281326132513292712130
private theorem box12112_24_gram769_checked : box12112_24_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram767_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram769_run (by decide +kernel)

def box12112_24_gram767 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372728575217183b263b37281528132 2 3 (71385907923566) box12112_24_gram768 box12112_24_gram769
private theorem box12112_24_gram767_checked : box12112_24_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram765_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram767_run box12112_24_gram767_left_eq box12112_24_gram767_right_eq box12112_24_gram768_checked box12112_24_gram769_checked

def box12112_24_gram765 : Tree 12 := .split 8 0xb263b3724210b2639362927165326032 2 8 (-128860601135486) box12112_24_gram766 box12112_24_gram767
private theorem box12112_24_gram765_checked : box12112_24_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram764_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram765_run box12112_24_gram765_left_eq box12112_24_gram765_right_eq box12112_24_gram766_checked box12112_24_gram767_checked

private theorem box12112_24_gram770_run : box12112_24_gram764_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram764_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram764_right

private def box12112_24_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram764_right 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram770_left : Option (Grid 12) := box12112_24_gram770_leftRows.map Grid.ofRows
private theorem box12112_24_gram770_left_eq : splitChild? row12112Orientation.signs box12112_24_gram764_right 0 0 2 8 (-128860601135486) false = box12112_24_gram770_left := by decide +kernel

private def box12112_24_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram764_right 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram770_right : Option (Grid 12) := box12112_24_gram770_rightRows.map Grid.ofRows
private theorem box12112_24_gram770_right_eq : splitChild? row12112Orientation.signs box12112_24_gram764_right 0 0 2 8 (-128860601135486) true = box12112_24_gram770_right := by decide +kernel

private def box12112_24_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram770_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724210b263b3724031439172859183b2639362927175217283718381528132))).map Grid.toRows)
private def box12112_24_gram771_run0 : Option (Grid 12) := box12112_24_gram771_run0Rows.map Grid.ofRows
private theorem box12112_24_gram771_run0_eq : (box12112_24_gram770_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724210b263b3724031439172859183b2639362927175217283718381528132)) = box12112_24_gram771_run0 := by decide +kernel

private theorem box12112_24_gram771_run : box12112_24_gram770_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724210b263b3724031439172859183b2639362927175217283718381528132) = box12112_24_gram771_run0 :=
  box12112_24_gram771_run0_eq

private def box12112_24_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram771_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram771_left : Option (Grid 12) := box12112_24_gram771_leftRows.map Grid.ofRows
private theorem box12112_24_gram771_left_eq : splitChild? row12112Orientation.signs box12112_24_gram771_run0 0 0 2 3 (71385907923566) false = box12112_24_gram771_left := by decide +kernel

private def box12112_24_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram771_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram771_right : Option (Grid 12) := box12112_24_gram771_rightRows.map Grid.ofRows
private theorem box12112_24_gram771_right_eq : splitChild? row12112Orientation.signs box12112_24_gram771_run0 0 0 2 3 (71385907923566) true = box12112_24_gram771_right := by decide +kernel

private def box12112_24_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram771_left.bind (run row12112Orientation.signs 21 0x4362643242b1b4514351425154ba51bab1a5a1949183b563b372b17293626532b4327132513243212130))).map Grid.toRows)
private def box12112_24_gram772_run0 : Option (Grid 12) := box12112_24_gram772_run0Rows.map Grid.ofRows
private theorem box12112_24_gram772_run0_eq : (box12112_24_gram771_left.bind (run row12112Orientation.signs 21 0x4362643242b1b4514351425154ba51bab1a5a1949183b563b372b17293626532b4327132513243212130)) = box12112_24_gram772_run0 := by decide +kernel

private theorem box12112_24_gram772_run : box12112_24_gram771_left.bind (run row12112Orientation.signs 21 0x4362643242b1b4514351425154ba51bab1a5a1949183b563b372b17293626532b4327132513243212130) = box12112_24_gram772_run0 :=
  box12112_24_gram772_run0_eq

def box12112_24_gram772 : Tree 12 := .close 21 0x4362643242b1b4514351425154ba51bab1a5a1949183b563b372b17293626532b4327132513243212130
private theorem box12112_24_gram772_checked : box12112_24_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram771_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram772_run (by decide +kernel)

private def box12112_24_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram771_right.bind (run row12112Orientation.signs 32 0x814384924362643242b19271b45143514251b521b42154ba51ba9286b1a5a1947283918371838673b563b2638453425353825182b372b172863276326532b4328132513243212130))).map Grid.toRows)
private def box12112_24_gram773_run0 : Option (Grid 12) := box12112_24_gram773_run0Rows.map Grid.ofRows
private theorem box12112_24_gram773_run0_eq : (box12112_24_gram771_right.bind (run row12112Orientation.signs 32 0x814384924362643242b19271b45143514251b521b42154ba51ba9286b1a5a1947283918371838673b563b2638453425353825182b372b172863276326532b4328132513243212130)) = box12112_24_gram773_run0 := by decide +kernel

private def box12112_24_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram773_run0.bind (run row12112Orientation.signs 4 0x8143849243626432))).map Grid.toRows)
private def box12112_24_gram773_run32 : Option (Grid 12) := box12112_24_gram773_run32Rows.map Grid.ofRows
private theorem box12112_24_gram773_run32_eq : (box12112_24_gram773_run0.bind (run row12112Orientation.signs 4 0x8143849243626432)) = box12112_24_gram773_run32 := by decide +kernel

private theorem box12112_24_gram773_run : box12112_24_gram771_right.bind (run row12112Orientation.signs 36 0x814384924362643242b19271b45143514251b521b42154ba51ba9286b1a5a1947283918371838673b563b2638453425353825182b372b172863276326532b4328132513243212130) = box12112_24_gram773_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x814384924362643242b19271b45143514251b521b42154ba51ba9286b1a5a1947283918371838673b563b2638453425353825182b372b172863276326532b4328132513243212130 box12112_24_gram773_run0_eq (box12112_24_gram773_run32_eq)

def box12112_24_gram773 : Tree 12 := .close 36 0x814384924362643242b19271b45143514251b521b42154ba51ba9286b1a5a1947283918371838673b563b2638453425353825182b372b172863276326532b4328132513243212130
private theorem box12112_24_gram773_checked : box12112_24_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram771_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram773_run (by decide +kernel)

def box12112_24_gram771 : Tree 12 := .split 21 0xb263b372b263b372b263b3724210b263b3724031439172859183b2639362927175217283718381528132 2 3 (71385907923566) box12112_24_gram772 box12112_24_gram773
private theorem box12112_24_gram771_checked : box12112_24_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram770_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram771_run box12112_24_gram771_left_eq box12112_24_gram771_right_eq box12112_24_gram772_checked box12112_24_gram773_checked

private def box12112_24_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram770_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372752172857183b26381528132))).map Grid.toRows)
private def box12112_24_gram774_run0 : Option (Grid 12) := box12112_24_gram774_run0Rows.map Grid.ofRows
private theorem box12112_24_gram774_run0_eq : (box12112_24_gram770_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372752172857183b26381528132)) = box12112_24_gram774_run0 := by decide +kernel

private theorem box12112_24_gram774_run : box12112_24_gram770_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372752172857183b26381528132) = box12112_24_gram774_run0 :=
  box12112_24_gram774_run0_eq

private def box12112_24_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram774_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram774_left : Option (Grid 12) := box12112_24_gram774_leftRows.map Grid.ofRows
private theorem box12112_24_gram774_left_eq : splitChild? row12112Orientation.signs box12112_24_gram774_run0 0 0 2 3 (71385907923566) false = box12112_24_gram774_left := by decide +kernel

private def box12112_24_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram774_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram774_right : Option (Grid 12) := box12112_24_gram774_rightRows.map Grid.ofRows
private theorem box12112_24_gram774_right_eq : splitChild? row12112Orientation.signs box12112_24_gram774_run0 0 0 2 3 (71385907923566) true = box12112_24_gram774_right := by decide +kernel

private def box12112_24_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram774_left.bind (run row12112Orientation.signs 30 0x21b7b1a4a194b263a982b372a152b4327132a2b14391a251b3214210b1a5a1947283b563b263b372b172936291626532b13271326132513292712130))).map Grid.toRows)
private def box12112_24_gram775_run0 : Option (Grid 12) := box12112_24_gram775_run0Rows.map Grid.ofRows
private theorem box12112_24_gram775_run0_eq : (box12112_24_gram774_left.bind (run row12112Orientation.signs 30 0x21b7b1a4a194b263a982b372a152b4327132a2b14391a251b3214210b1a5a1947283b563b263b372b172936291626532b13271326132513292712130)) = box12112_24_gram775_run0 := by decide +kernel

private theorem box12112_24_gram775_run : box12112_24_gram774_left.bind (run row12112Orientation.signs 30 0x21b7b1a4a194b263a982b372a152b4327132a2b14391a251b3214210b1a5a1947283b563b263b372b172936291626532b13271326132513292712130) = box12112_24_gram775_run0 :=
  box12112_24_gram775_run0_eq

def box12112_24_gram775 : Tree 12 := .close 30 0x21b7b1a4a194b263a982b372a152b4327132a2b14391a251b3214210b1a5a1947283b563b263b372b172936291626532b13271326132513292712130
private theorem box12112_24_gram775_checked : box12112_24_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram774_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram775_run (by decide +kernel)

private def box12112_24_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram774_right.bind (run row12112Orientation.signs 32 0xb241b42142104296b263b372b172b43264514031432154bab43243914210b1a5a19472837183b563b2634253b372936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_24_gram776_run0 : Option (Grid 12) := box12112_24_gram776_run0Rows.map Grid.ofRows
private theorem box12112_24_gram776_run0_eq : (box12112_24_gram774_right.bind (run row12112Orientation.signs 32 0xb241b42142104296b263b372b172b43264514031432154bab43243914210b1a5a19472837183b563b2634253b372936291628152653281326132513292712130)) = box12112_24_gram776_run0 := by decide +kernel

private theorem box12112_24_gram776_run : box12112_24_gram774_right.bind (run row12112Orientation.signs 32 0xb241b42142104296b263b372b172b43264514031432154bab43243914210b1a5a19472837183b563b2634253b372936291628152653281326132513292712130) = box12112_24_gram776_run0 :=
  box12112_24_gram776_run0_eq

def box12112_24_gram776 : Tree 12 := .close 32 0xb241b42142104296b263b372b172b43264514031432154bab43243914210b1a5a19472837183b563b2634253b372936291628152653281326132513292712130
private theorem box12112_24_gram776_checked : box12112_24_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram776_run (by decide +kernel)

def box12112_24_gram774 : Tree 12 := .split 15 0xb263b372b263b372b263b3727285b263b372752172857183b26381528132 2 3 (71385907923566) box12112_24_gram775 box12112_24_gram776
private theorem box12112_24_gram774_checked : box12112_24_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram770_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram774_run box12112_24_gram774_left_eq box12112_24_gram774_right_eq box12112_24_gram775_checked box12112_24_gram776_checked

def box12112_24_gram770 : Tree 12 := .split 0 0x0 2 8 (-128860601135486) box12112_24_gram771 box12112_24_gram774
private theorem box12112_24_gram770_checked : box12112_24_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram764_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram770_run box12112_24_gram770_left_eq box12112_24_gram770_right_eq box12112_24_gram771_checked box12112_24_gram774_checked

def box12112_24_gram764 : Tree 12 := .split 7 0x7285752172834253b16251322130 3 6 (54727129396237) box12112_24_gram765 box12112_24_gram770
private theorem box12112_24_gram764_checked : box12112_24_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram752_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram764_run box12112_24_gram764_left_eq box12112_24_gram764_right_eq box12112_24_gram765_checked box12112_24_gram770_checked

def box12112_24_gram752 : Tree 12 := .split 2 0x91727285 2 3 (64986229860836) box12112_24_gram753 box12112_24_gram764
private theorem box12112_24_gram752_checked : box12112_24_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram744_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram752_run box12112_24_gram752_left_eq box12112_24_gram752_right_eq box12112_24_gram753_checked box12112_24_gram764_checked

def box12112_24_gram744 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-140224205541156) box12112_24_gram745 box12112_24_gram752
theorem box12112_24_gram744_checked : box12112_24_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram714_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram744_run box12112_24_gram744_left_eq box12112_24_gram744_right_eq box12112_24_gram745_checked box12112_24_gram752_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
