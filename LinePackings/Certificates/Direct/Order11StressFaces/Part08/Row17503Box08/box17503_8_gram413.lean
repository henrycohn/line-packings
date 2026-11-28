module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram413_run : box17503_8_gram351_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram351_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram351_right

private def box17503_8_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram351_right 0 0 1 8 (149137040706825) false).map Grid.toRows)
private def box17503_8_gram413_left : Option (Grid 11) := box17503_8_gram413_leftRows.map Grid.ofRows
private theorem box17503_8_gram413_left_eq : splitChild? row17503Orientation.signs box17503_8_gram351_right 0 0 1 8 (149137040706825) false = box17503_8_gram413_left := by decide +kernel

private def box17503_8_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram351_right 0 0 1 8 (149137040706825) true).map Grid.toRows)
private def box17503_8_gram413_right : Option (Grid 11) := box17503_8_gram413_rightRows.map Grid.ofRows
private theorem box17503_8_gram413_right_eq : splitChild? row17503Orientation.signs box17503_8_gram351_right 0 0 1 8 (149137040706825) true = box17503_8_gram413_right := by decide +kernel

private def box17503_8_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram413_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram414_run0 : Option (Grid 11) := box17503_8_gram414_run0Rows.map Grid.ofRows
private theorem box17503_8_gram414_run0_eq : (box17503_8_gram413_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram414_run0 := by decide +kernel

private theorem box17503_8_gram414_run : box17503_8_gram413_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram414_run0 :=
  box17503_8_gram414_run0_eq

def box17503_8_gram414 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram414_checked : box17503_8_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram413_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram414_run (by decide +kernel)

private theorem box17503_8_gram415_run : box17503_8_gram413_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram413_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram413_right

private def box17503_8_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram413_right 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram415_left : Option (Grid 11) := box17503_8_gram415_leftRows.map Grid.ofRows
private theorem box17503_8_gram415_left_eq : splitChild? row17503Orientation.signs box17503_8_gram413_right 0 0 1 10 (71858036567557) false = box17503_8_gram415_left := by decide +kernel

private def box17503_8_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram413_right 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram415_right : Option (Grid 11) := box17503_8_gram415_rightRows.map Grid.ofRows
private theorem box17503_8_gram415_right_eq : splitChild? row17503Orientation.signs box17503_8_gram413_right 0 0 1 10 (71858036567557) true = box17503_8_gram415_right := by decide +kernel

private def box17503_8_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram415_left.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a575a154a151a7518375a853a851a8a381))).map Grid.toRows)
private def box17503_8_gram416_run0 : Option (Grid 11) := box17503_8_gram416_run0Rows.map Grid.ofRows
private theorem box17503_8_gram416_run0_eq : (box17503_8_gram415_left.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a575a154a151a7518375a853a851a8a381)) = box17503_8_gram416_run0 := by decide +kernel

private def box17503_8_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram416_run0.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a5))).map Grid.toRows)
private def box17503_8_gram416_run8 : Option (Grid 11) := box17503_8_gram416_run8Rows.map Grid.ofRows
private theorem box17503_8_gram416_run8_eq : (box17503_8_gram416_run0.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a5)) = box17503_8_gram416_run8 := by decide +kernel

private def box17503_8_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram416_run8.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a087))).map Grid.toRows)
private def box17503_8_gram416_run16 : Option (Grid 11) := box17503_8_gram416_run16Rows.map Grid.ofRows
private theorem box17503_8_gram416_run16_eq : (box17503_8_gram416_run8.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a087)) = box17503_8_gram416_run16 := by decide +kernel

private def box17503_8_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram416_run16.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a8))).map Grid.toRows)
private def box17503_8_gram416_run24 : Option (Grid 11) := box17503_8_gram416_run24Rows.map Grid.ofRows
private theorem box17503_8_gram416_run24_eq : (box17503_8_gram416_run16.bind (run row17503Orientation.signs 8 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a8)) = box17503_8_gram416_run24 := by decide +kernel

private def box17503_8_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram416_run24.bind (run row17503Orientation.signs 6 0x7462643274a143a142a1a371))).map Grid.toRows)
private def box17503_8_gram416_run32 : Option (Grid 11) := box17503_8_gram416_run32Rows.map Grid.ofRows
private theorem box17503_8_gram416_run32_eq : (box17503_8_gram416_run24.bind (run row17503Orientation.signs 6 0x7462643274a143a142a1a371)) = box17503_8_gram416_run32 := by decide +kernel

private theorem box17503_8_gram416_run : box17503_8_gram415_left.bind (run row17503Orientation.signs 38 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a575a154a151a7518375a853a851a8a381) = box17503_8_gram416_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a575a154a151a7518375a853a851a8a381 box17503_8_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a5 box17503_8_gram416_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a087 box17503_8_gram416_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a8 box17503_8_gram416_run24_eq (box17503_8_gram416_run32_eq))))

def box17503_8_gram416 : Tree 11 := .close 38 0x7462643274a143a142a1a37132717451a2517251425121a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a881a787a575a154a151a7518375a853a851a8a381
private theorem box17503_8_gram416_checked : box17503_8_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram415_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram416_run (by decide +kernel)

private theorem box17503_8_gram417_run : box17503_8_gram415_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram415_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram415_right

private def box17503_8_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram415_right 0 0 8 10 (-21366643384857) false).map Grid.toRows)
private def box17503_8_gram417_left : Option (Grid 11) := box17503_8_gram417_leftRows.map Grid.ofRows
private theorem box17503_8_gram417_left_eq : splitChild? row17503Orientation.signs box17503_8_gram415_right 0 0 8 10 (-21366643384857) false = box17503_8_gram417_left := by decide +kernel

private def box17503_8_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram415_right 0 0 8 10 (-21366643384857) true).map Grid.toRows)
private def box17503_8_gram417_right : Option (Grid 11) := box17503_8_gram417_rightRows.map Grid.ofRows
private theorem box17503_8_gram417_right_eq : splitChild? row17503Orientation.signs box17503_8_gram415_right 0 0 8 10 (-21366643384857) true = box17503_8_gram417_right := by decide +kernel

private theorem box17503_8_gram418_run : box17503_8_gram417_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram417_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram417_left

private def box17503_8_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram417_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram418_left : Option (Grid 11) := box17503_8_gram418_leftRows.map Grid.ofRows
private theorem box17503_8_gram418_left_eq : splitChild? row17503Orientation.signs box17503_8_gram417_left 0 0 1 8 (173611780115567) false = box17503_8_gram418_left := by decide +kernel

private def box17503_8_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram417_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram418_right : Option (Grid 11) := box17503_8_gram418_rightRows.map Grid.ofRows
private theorem box17503_8_gram418_right_eq : splitChild? row17503Orientation.signs box17503_8_gram417_left 0 0 1 8 (173611780115567) true = box17503_8_gram418_right := by decide +kernel

private def box17503_8_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram418_left.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a197818270723051a8a18771835183708387a17481873153a871a887a3a3818031))).map Grid.toRows)
private def box17503_8_gram419_run0 : Option (Grid 11) := box17503_8_gram419_run0Rows.map Grid.ofRows
private theorem box17503_8_gram419_run0_eq : (box17503_8_gram418_left.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a197818270723051a8a18771835183708387a17481873153a871a887a3a3818031)) = box17503_8_gram419_run0 := by decide +kernel

private def box17503_8_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram419_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a197818270723051a8a187718351837083))).map Grid.toRows)
private def box17503_8_gram419_run8 : Option (Grid 11) := box17503_8_gram419_run8Rows.map Grid.ofRows
private theorem box17503_8_gram419_run8_eq : (box17503_8_gram419_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a197818270723051a8a187718351837083)) = box17503_8_gram419_run8 := by decide +kernel

private def box17503_8_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram419_run8.bind (run row17503Orientation.signs 7 0x927692857285957475a174a154a1))).map Grid.toRows)
private def box17503_8_gram419_run16 : Option (Grid 11) := box17503_8_gram419_run16Rows.map Grid.ofRows
private theorem box17503_8_gram419_run16_eq : (box17503_8_gram419_run8.bind (run row17503Orientation.signs 7 0x927692857285957475a174a154a1)) = box17503_8_gram419_run16 := by decide +kernel

private theorem box17503_8_gram419_run : box17503_8_gram418_left.bind (run row17503Orientation.signs 23 0x927692857285957475a174a154a197818270723051a8a18771835183708387a17481873153a871a887a3a3818031) = box17503_8_gram419_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x927692857285957475a174a154a197818270723051a8a18771835183708387a17481873153a871a887a3a3818031 box17503_8_gram419_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x927692857285957475a174a154a197818270723051a8a187718351837083 box17503_8_gram419_run8_eq (box17503_8_gram419_run16_eq))

def box17503_8_gram419 : Tree 11 := .close 23 0x927692857285957475a174a154a197818270723051a8a18771835183708387a17481873153a871a887a3a3818031
private theorem box17503_8_gram419_checked : box17503_8_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram418_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram419_run (by decide +kernel)

private def box17503_8_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram418_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_8_gram420_run0 : Option (Grid 11) := box17503_8_gram420_run0Rows.map Grid.ofRows
private theorem box17503_8_gram420_run0_eq : (box17503_8_gram418_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_8_gram420_run0 := by decide +kernel

private theorem box17503_8_gram420_run : box17503_8_gram418_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_8_gram420_run0 :=
  box17503_8_gram420_run0_eq

private def box17503_8_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram420_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram420_left : Option (Grid 11) := box17503_8_gram420_leftRows.map Grid.ofRows
private theorem box17503_8_gram420_left_eq : splitChild? row17503Orientation.signs box17503_8_gram420_run0 0 0 1 10 (84480884863232) false = box17503_8_gram420_left := by decide +kernel

private def box17503_8_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram420_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram420_right : Option (Grid 11) := box17503_8_gram420_rightRows.map Grid.ofRows
private theorem box17503_8_gram420_right_eq : splitChild? row17503Orientation.signs box17503_8_gram420_run0 0 0 1 10 (84480884863232) true = box17503_8_gram420_right := by decide +kernel

private def box17503_8_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram420_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a871873153a871a8918487a3918384a1a381a371))).map Grid.toRows)
private def box17503_8_gram421_run0 : Option (Grid 11) := box17503_8_gram421_run0Rows.map Grid.ofRows
private theorem box17503_8_gram421_run0_eq : (box17503_8_gram420_left.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a871873153a871a8918487a3918384a1a381a371)) = box17503_8_gram421_run0 := by decide +kernel

private def box17503_8_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram421_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a8718731))).map Grid.toRows)
private def box17503_8_gram421_run8 : Option (Grid 11) := box17503_8_gram421_run8Rows.map Grid.ofRows
private theorem box17503_8_gram421_run8_eq : (box17503_8_gram421_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a8718731)) = box17503_8_gram421_run8 := by decide +kernel

private def box17503_8_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram421_run8.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a79183))).map Grid.toRows)
private def box17503_8_gram421_run16 : Option (Grid 11) := box17503_8_gram421_run16Rows.map Grid.ofRows
private theorem box17503_8_gram421_run16_eq : (box17503_8_gram421_run8.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a79183)) = box17503_8_gram421_run16 := by decide +kernel

private def box17503_8_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram421_run16.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a251))).map Grid.toRows)
private def box17503_8_gram421_run24 : Option (Grid 11) := box17503_8_gram421_run24Rows.map Grid.ofRows
private theorem box17503_8_gram421_run24_eq : (box17503_8_gram421_run16.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a251)) = box17503_8_gram421_run24 := by decide +kernel

private def box17503_8_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram421_run24.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184))).map Grid.toRows)
private def box17503_8_gram421_run32 : Option (Grid 11) := box17503_8_gram421_run32Rows.map Grid.ofRows
private theorem box17503_8_gram421_run32_eq : (box17503_8_gram421_run24.bind (run row17503Orientation.signs 8 0x9062605292a16571a25121a090a850a85187a087927661949184)) = box17503_8_gram421_run32 := by decide +kernel

private def box17503_8_gram421_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram421_run32.bind (run row17503Orientation.signs 5 0x9062605292a16571a251))).map Grid.toRows)
private def box17503_8_gram421_run40 : Option (Grid 11) := box17503_8_gram421_run40Rows.map Grid.ofRows
private theorem box17503_8_gram421_run40_eq : (box17503_8_gram421_run32.bind (run row17503Orientation.signs 5 0x9062605292a16571a251)) = box17503_8_gram421_run40 := by decide +kernel

private theorem box17503_8_gram421_run : box17503_8_gram420_left.bind (run row17503Orientation.signs 45 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a871873153a871a8918487a3918384a1a381a371) = box17503_8_gram421_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a871873153a871a8918487a3918384a1a381a371 box17503_8_gram421_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a8718731 box17503_8_gram421_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a79183 box17503_8_gram421_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a251 box17503_8_gram421_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a16571a25121a090a850a85187a087927661949184 box17503_8_gram421_run32_eq (box17503_8_gram421_run40_eq)))))

def box17503_8_gram421 : Tree 11 := .close 45 0x9062605292a16571a25121a090a850a85187a087927661949184a974607375a184a174a19781a871a25190317031723071a851a864a781a791835183708387a174a174819381a871873153a871a8918487a3918384a1a381a371
private theorem box17503_8_gram421_checked : box17503_8_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram420_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram421_run (by decide +kernel)

private def box17503_8_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram420_right.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a151a851a4918487a3918384a1a381a371))).map Grid.toRows)
private def box17503_8_gram422_run0 : Option (Grid 11) := box17503_8_gram422_run0Rows.map Grid.ofRows
private theorem box17503_8_gram422_run0_eq : (box17503_8_gram420_right.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a151a851a4918487a3918384a1a381a371)) = box17503_8_gram422_run0 := by decide +kernel

private def box17503_8_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_run0.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a1))).map Grid.toRows)
private def box17503_8_gram422_run8 : Option (Grid 11) := box17503_8_gram422_run8Rows.map Grid.ofRows
private theorem box17503_8_gram422_run8_eq : (box17503_8_gram422_run0.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a1)) = box17503_8_gram422_run8 := by decide +kernel

private def box17503_8_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_run8.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381))).map Grid.toRows)
private def box17503_8_gram422_run16 : Option (Grid 11) := box17503_8_gram422_run16Rows.map Grid.ofRows
private theorem box17503_8_gram422_run16_eq : (box17503_8_gram422_run8.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381)) = box17503_8_gram422_run16 := by decide +kernel

private def box17503_8_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_run16.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a197819381))).map Grid.toRows)
private def box17503_8_gram422_run24 : Option (Grid 11) := box17503_8_gram422_run24Rows.map Grid.ofRows
private theorem box17503_8_gram422_run24_eq : (box17503_8_gram422_run16.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a197819381)) = box17503_8_gram422_run24 := by decide +kernel

private def box17503_8_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_run24.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a1))).map Grid.toRows)
private def box17503_8_gram422_run32 : Option (Grid 11) := box17503_8_gram422_run32Rows.map Grid.ofRows
private theorem box17503_8_gram422_run32_eq : (box17503_8_gram422_run24.bind (run row17503Orientation.signs 8 0xa97491839381a251518797a175a15187a974918375a1)) = box17503_8_gram422_run32 := by decide +kernel

private def box17503_8_gram422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_run32.bind (run row17503Orientation.signs 3 0xa97491839381))).map Grid.toRows)
private def box17503_8_gram422_run40 : Option (Grid 11) := box17503_8_gram422_run40Rows.map Grid.ofRows
private theorem box17503_8_gram422_run40_eq : (box17503_8_gram422_run32.bind (run row17503Orientation.signs 3 0xa97491839381)) = box17503_8_gram422_run40 := by decide +kernel

private theorem box17503_8_gram422_run : box17503_8_gram420_right.bind (run row17503Orientation.signs 43 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a151a851a4918487a3918384a1a381a371) = box17503_8_gram422_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a151a851a4918487a3918384a1a381a371 box17503_8_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a1 box17503_8_gram422_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381 box17503_8_gram422_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a197819381 box17503_8_gram422_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa97491839381a251518797a175a15187a974918375a1 box17503_8_gram422_run32_eq (box17503_8_gram422_run40_eq)))))

private def box17503_8_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram422_run40 0 0 8 10 (-33989491680532) false).map Grid.toRows)
private def box17503_8_gram422_left : Option (Grid 11) := box17503_8_gram422_leftRows.map Grid.ofRows
private theorem box17503_8_gram422_left_eq : splitChild? row17503Orientation.signs box17503_8_gram422_run40 0 0 8 10 (-33989491680532) false = box17503_8_gram422_left := by decide +kernel

private def box17503_8_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram422_run40 0 0 8 10 (-33989491680532) true).map Grid.toRows)
private def box17503_8_gram422_right : Option (Grid 11) := box17503_8_gram422_rightRows.map Grid.ofRows
private theorem box17503_8_gram422_right_eq : splitChild? row17503Orientation.signs box17503_8_gram422_run40 0 0 8 10 (-33989491680532) true = box17503_8_gram422_right := by decide +kernel

private def box17503_8_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_left.bind (run row17503Orientation.signs 8 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a1703182a071a851a884a7a285a97497a182a0))).map Grid.toRows)
private def box17503_8_gram423_run0 : Option (Grid 11) := box17503_8_gram423_run0Rows.map Grid.ofRows
private theorem box17503_8_gram423_run0_eq : (box17503_8_gram422_left.bind (run row17503Orientation.signs 8 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a1703182a071a851a884a7a285a97497a182a0)) = box17503_8_gram423_run0 := by decide +kernel

private def box17503_8_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram423_run0.bind (run row17503Orientation.signs 8 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a17031))).map Grid.toRows)
private def box17503_8_gram423_run8 : Option (Grid 11) := box17503_8_gram423_run8Rows.map Grid.ofRows
private theorem box17503_8_gram423_run8_eq : (box17503_8_gram423_run0.bind (run row17503Orientation.signs 8 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a17031)) = box17503_8_gram423_run8 := by decide +kernel

private def box17503_8_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram423_run8.bind (run row17503Orientation.signs 8 0xa192913292a1a251a92121a05120321021a950a8a0879276))).map Grid.toRows)
private def box17503_8_gram423_run16 : Option (Grid 11) := box17503_8_gram423_run16Rows.map Grid.ofRows
private theorem box17503_8_gram423_run16_eq : (box17503_8_gram423_run8.bind (run row17503Orientation.signs 8 0xa192913292a1a251a92121a05120321021a950a8a0879276)) = box17503_8_gram423_run16 := by decide +kernel

private def box17503_8_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram423_run16.bind (run row17503Orientation.signs 4 0xa192913292a1a251))).map Grid.toRows)
private def box17503_8_gram423_run24 : Option (Grid 11) := box17503_8_gram423_run24Rows.map Grid.ofRows
private theorem box17503_8_gram423_run24_eq : (box17503_8_gram423_run16.bind (run row17503Orientation.signs 4 0xa192913292a1a251)) = box17503_8_gram423_run24 := by decide +kernel

private theorem box17503_8_gram423_run : box17503_8_gram422_left.bind (run row17503Orientation.signs 28 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a1703182a071a851a884a7a285a97497a182a0) = box17503_8_gram423_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a1703182a071a851a884a7a285a97497a182a0 box17503_8_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a17031 box17503_8_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa192913292a1a251a92121a05120321021a950a8a0879276 box17503_8_gram423_run16_eq (box17503_8_gram423_run24_eq)))

def box17503_8_gram423 : Tree 11 := .close 28 0xa192913292a1a251a92121a05120321021a950a8a0879276a28572859184a97497a175a174a1703182a071a851a884a7a285a97497a182a0
private theorem box17503_8_gram423_checked : box17503_8_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram422_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram423_run (by decide +kernel)

private def box17503_8_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram422_right.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187a087a2859184708387a175a184a182a0))).map Grid.toRows)
private def box17503_8_gram424_run0 : Option (Grid 11) := box17503_8_gram424_run0Rows.map Grid.ofRows
private theorem box17503_8_gram424_run0_eq : (box17503_8_gram422_right.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187a087a2859184708387a175a184a182a0)) = box17503_8_gram424_run0 := by decide +kernel

private def box17503_8_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram424_run0.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187))).map Grid.toRows)
private def box17503_8_gram424_run8 : Option (Grid 11) := box17503_8_gram424_run8Rows.map Grid.ofRows
private theorem box17503_8_gram424_run8_eq : (box17503_8_gram424_run0.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187)) = box17503_8_gram424_run8 := by decide +kernel

private def box17503_8_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram424_run8.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a2518031))).map Grid.toRows)
private def box17503_8_gram424_run16 : Option (Grid 11) := box17503_8_gram424_run16Rows.map Grid.ofRows
private theorem box17503_8_gram424_run16_eq : (box17503_8_gram424_run8.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a2518031)) = box17503_8_gram424_run16 := by decide +kernel

private def box17503_8_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram424_run16.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a083))).map Grid.toRows)
private def box17503_8_gram424_run24 : Option (Grid 11) := box17503_8_gram424_run24Rows.map Grid.ofRows
private theorem box17503_8_gram424_run24_eq : (box17503_8_gram424_run16.bind (run row17503Orientation.signs 8 0x512021a950a851a7927672859184a974a083)) = box17503_8_gram424_run24 := by decide +kernel

private def box17503_8_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram424_run24.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_8_gram424_run32 : Option (Grid 11) := box17503_8_gram424_run32Rows.map Grid.ofRows
private theorem box17503_8_gram424_run32_eq : (box17503_8_gram424_run24.bind (run row17503Orientation.signs 1 0x5120)) = box17503_8_gram424_run32 := by decide +kernel

private theorem box17503_8_gram424_run : box17503_8_gram422_right.bind (run row17503Orientation.signs 33 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187a087a2859184708387a175a184a182a0) = box17503_8_gram424_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187a087a2859184708387a175a184a182a0 box17503_8_gram424_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187 box17503_8_gram424_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a2518031 box17503_8_gram424_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a950a851a7927672859184a974a083 box17503_8_gram424_run24_eq (box17503_8_gram424_run32_eq))))

def box17503_8_gram424 : Tree 11 := .close 33 0x512021a950a851a7927672859184a974a08375a184a174a192a19781a371a251803182a0215075a871a851a850a881a75187a087a2859184708387a175a184a182a0
private theorem box17503_8_gram424_checked : box17503_8_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram422_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram424_run (by decide +kernel)

def box17503_8_gram422 : Tree 11 := .split 43 0xa97491839381a251518797a175a15187a974918375a19381518775a15187918375a1978193815187a0879183a08375a174a174819381a37175a871a851a85187708387a175a151a851a4918487a3918384a1a381a371 8 10 (-33989491680532) box17503_8_gram423 box17503_8_gram424
private theorem box17503_8_gram422_checked : box17503_8_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram420_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram422_run box17503_8_gram422_left_eq box17503_8_gram422_right_eq box17503_8_gram423_checked box17503_8_gram424_checked

def box17503_8_gram420 : Tree 11 := .split 2 0x84318031 1 10 (84480884863232) box17503_8_gram421 box17503_8_gram422
private theorem box17503_8_gram420_checked : box17503_8_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram418_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram420_run box17503_8_gram420_left_eq box17503_8_gram420_right_eq box17503_8_gram421_checked box17503_8_gram422_checked

def box17503_8_gram418 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram419 box17503_8_gram420
private theorem box17503_8_gram418_checked : box17503_8_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram417_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram418_run box17503_8_gram418_left_eq box17503_8_gram418_right_eq box17503_8_gram419_checked box17503_8_gram420_checked

private def box17503_8_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram417_right.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a787a575a154a151a7518375a853a8a381))).map Grid.toRows)
private def box17503_8_gram425_run0 : Option (Grid 11) := box17503_8_gram425_run0Rows.map Grid.ofRows
private theorem box17503_8_gram425_run0_eq : (box17503_8_gram417_right.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a787a575a154a151a7518375a853a8a381)) = box17503_8_gram425_run0 := by decide +kernel

private def box17503_8_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram425_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a7))).map Grid.toRows)
private def box17503_8_gram425_run8 : Option (Grid 11) := box17503_8_gram425_run8Rows.map Grid.ofRows
private theorem box17503_8_gram425_run8_eq : (box17503_8_gram425_run0.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a7)) = box17503_8_gram425_run8 := by decide +kernel

private def box17503_8_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram425_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a08791837083))).map Grid.toRows)
private def box17503_8_gram425_run16 : Option (Grid 11) := box17503_8_gram425_run16Rows.map Grid.ofRows
private theorem box17503_8_gram425_run16_eq : (box17503_8_gram425_run8.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a08791837083)) = box17503_8_gram425_run16 := by decide +kernel

private def box17503_8_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram425_run16.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a250))).map Grid.toRows)
private def box17503_8_gram425_run24 : Option (Grid 11) := box17503_8_gram425_run24Rows.map Grid.ofRows
private theorem box17503_8_gram425_run24_eq : (box17503_8_gram425_run16.bind (run row17503Orientation.signs 8 0x927692857285957475a174a154a1978182a0a250)) = box17503_8_gram425_run24 := by decide +kernel

private def box17503_8_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram425_run24.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_8_gram425_run32 : Option (Grid 11) := box17503_8_gram425_run32Rows.map Grid.ofRows
private theorem box17503_8_gram425_run32_eq : (box17503_8_gram425_run24.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_8_gram425_run32 := by decide +kernel

private theorem box17503_8_gram425_run : box17503_8_gram417_right.bind (run row17503Orientation.signs 34 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a787a575a154a151a7518375a853a8a381) = box17503_8_gram425_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a787a575a154a151a7518375a853a8a381 box17503_8_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a7 box17503_8_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a08791837083 box17503_8_gram425_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x927692857285957475a174a154a1978182a0a250 box17503_8_gram425_run24_eq (box17503_8_gram425_run32_eq))))

def box17503_8_gram425 : Tree 11 := .close 34 0x927692857285957475a174a154a1978182a0a25071a851a850a881a7a187a087918370838173807387a1a8717451873171a881a787a575a154a151a7518375a853a8a381
private theorem box17503_8_gram425_checked : box17503_8_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram417_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram425_run (by decide +kernel)

def box17503_8_gram417 : Tree 11 := .split 0 0x0 8 10 (-21366643384857) box17503_8_gram418 box17503_8_gram425
private theorem box17503_8_gram417_checked : box17503_8_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram415_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram417_run box17503_8_gram417_left_eq box17503_8_gram417_right_eq box17503_8_gram418_checked box17503_8_gram425_checked

def box17503_8_gram415 : Tree 11 := .split 0 0x0 1 10 (71858036567557) box17503_8_gram416 box17503_8_gram417
private theorem box17503_8_gram415_checked : box17503_8_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram413_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram415_run box17503_8_gram415_left_eq box17503_8_gram415_right_eq box17503_8_gram416_checked box17503_8_gram417_checked

def box17503_8_gram413 : Tree 11 := .split 0 0x0 1 8 (149137040706825) box17503_8_gram414 box17503_8_gram415
theorem box17503_8_gram413_checked : box17503_8_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram351_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram413_run box17503_8_gram413_left_eq box17503_8_gram413_right_eq box17503_8_gram414_checked box17503_8_gram415_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
