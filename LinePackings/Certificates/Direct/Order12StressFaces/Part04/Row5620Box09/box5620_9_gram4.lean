module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

/-! # Gram checks for row 5620 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_9_gram4_run : box5620_9_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram3_left

private def box5620_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram3_left 0 0 1 9 (65390315839521) false).map Grid.toRows)
private def box5620_9_gram4_left : Option (Grid 12) := box5620_9_gram4_leftRows.map Grid.ofRows
private theorem box5620_9_gram4_left_eq : splitChild? row5620Orientation.signs box5620_9_gram3_left 0 0 1 9 (65390315839521) false = box5620_9_gram4_left := by decide +kernel

private def box5620_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram3_left 0 0 1 9 (65390315839521) true).map Grid.toRows)
private def box5620_9_gram4_right : Option (Grid 12) := box5620_9_gram4_rightRows.map Grid.ofRows
private theorem box5620_9_gram4_right_eq : splitChild? row5620Orientation.signs box5620_9_gram3_left 0 0 1 9 (65390315839521) true = box5620_9_gram4_right := by decide +kernel

private theorem box5620_9_gram5_run : box5620_9_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram4_left

private def box5620_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram4_left 0 0 3 9 (-168056585588213) false).map Grid.toRows)
private def box5620_9_gram5_left : Option (Grid 12) := box5620_9_gram5_leftRows.map Grid.ofRows
private theorem box5620_9_gram5_left_eq : splitChild? row5620Orientation.signs box5620_9_gram4_left 0 0 3 9 (-168056585588213) false = box5620_9_gram5_left := by decide +kernel

private def box5620_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram4_left 0 0 3 9 (-168056585588213) true).map Grid.toRows)
private def box5620_9_gram5_right : Option (Grid 12) := box5620_9_gram5_rightRows.map Grid.ofRows
private theorem box5620_9_gram5_right_eq : splitChild? row5620Orientation.signs box5620_9_gram4_left 0 0 3 9 (-168056585588213) true = box5620_9_gram5_right := by decide +kernel

private theorem box5620_9_gram6_run : box5620_9_gram5_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram5_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram5_left

private def box5620_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram5_left 0 0 7 9 (-184461637789601) false).map Grid.toRows)
private def box5620_9_gram6_left : Option (Grid 12) := box5620_9_gram6_leftRows.map Grid.ofRows
private theorem box5620_9_gram6_left_eq : splitChild? row5620Orientation.signs box5620_9_gram5_left 0 0 7 9 (-184461637789601) false = box5620_9_gram6_left := by decide +kernel

private def box5620_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram5_left 0 0 7 9 (-184461637789601) true).map Grid.toRows)
private def box5620_9_gram6_right : Option (Grid 12) := box5620_9_gram6_rightRows.map Grid.ofRows
private theorem box5620_9_gram6_right_eq : splitChild? row5620Orientation.signs box5620_9_gram5_left 0 0 7 9 (-184461637789601) true = box5620_9_gram6_right := by decide +kernel

private theorem box5620_9_gram7_run : box5620_9_gram6_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram6_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram6_left

private def box5620_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram6_left 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5620_9_gram7_left : Option (Grid 12) := box5620_9_gram7_leftRows.map Grid.ofRows
private theorem box5620_9_gram7_left_eq : splitChild? row5620Orientation.signs box5620_9_gram6_left 0 0 3 9 (-187769413898027) false = box5620_9_gram7_left := by decide +kernel

private def box5620_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram6_left 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5620_9_gram7_right : Option (Grid 12) := box5620_9_gram7_rightRows.map Grid.ofRows
private theorem box5620_9_gram7_right_eq : splitChild? row5620Orientation.signs box5620_9_gram6_left 0 0 3 9 (-187769413898027) true = box5620_9_gram7_right := by decide +kernel

private def box5620_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram7_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram8_run0 : Option (Grid 12) := box5620_9_gram8_run0Rows.map Grid.ofRows
private theorem box5620_9_gram8_run0_eq : (box5620_9_gram7_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram8_run0 := by decide +kernel

private theorem box5620_9_gram8_run : box5620_9_gram7_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram8_run0 :=
  box5620_9_gram8_run0_eq

def box5620_9_gram8 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram8_checked : box5620_9_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram8_run (by decide +kernel)

private def box5620_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram7_right.bind (run row5620Orientation.signs 8 0x6173904340314391a193a397769371939063))).map Grid.toRows)
private def box5620_9_gram9_run0 : Option (Grid 12) := box5620_9_gram9_run0Rows.map Grid.ofRows
private theorem box5620_9_gram9_run0_eq : (box5620_9_gram7_right.bind (run row5620Orientation.signs 8 0x6173904340314391a193a397769371939063)) = box5620_9_gram9_run0 := by decide +kernel

private def box5620_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram9_run0.bind (run row5620Orientation.signs 1 0x6173))).map Grid.toRows)
private def box5620_9_gram9_run8 : Option (Grid 12) := box5620_9_gram9_run8Rows.map Grid.ofRows
private theorem box5620_9_gram9_run8_eq : (box5620_9_gram9_run0.bind (run row5620Orientation.signs 1 0x6173)) = box5620_9_gram9_run8 := by decide +kernel

private theorem box5620_9_gram9_run : box5620_9_gram7_right.bind (run row5620Orientation.signs 9 0x6173904340314391a193a397769371939063) = box5620_9_gram9_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x6173904340314391a193a397769371939063 box5620_9_gram9_run0_eq (box5620_9_gram9_run8_eq)

private def box5620_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram9_run8 0 0 1 9 (40391612073583) false).map Grid.toRows)
private def box5620_9_gram9_left : Option (Grid 12) := box5620_9_gram9_leftRows.map Grid.ofRows
private theorem box5620_9_gram9_left_eq : splitChild? row5620Orientation.signs box5620_9_gram9_run8 0 0 1 9 (40391612073583) false = box5620_9_gram9_left := by decide +kernel

private def box5620_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram9_run8 0 0 1 9 (40391612073583) true).map Grid.toRows)
private def box5620_9_gram9_right : Option (Grid 12) := box5620_9_gram9_rightRows.map Grid.ofRows
private theorem box5620_9_gram9_right_eq : splitChild? row5620Orientation.signs box5620_9_gram9_run8 0 0 1 9 (40391612073583) true = box5620_9_gram9_right := by decide +kernel

private def box5620_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram9_left.bind (run row5620Orientation.signs 8 0x92a5a2919521a1902190512051a9a09250626091926190312190))).map Grid.toRows)
private def box5620_9_gram10_run0 : Option (Grid 12) := box5620_9_gram10_run0Rows.map Grid.ofRows
private theorem box5620_9_gram10_run0_eq : (box5620_9_gram9_left.bind (run row5620Orientation.signs 8 0x92a5a2919521a1902190512051a9a09250626091926190312190)) = box5620_9_gram10_run0 := by decide +kernel

private def box5620_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram10_run0.bind (run row5620Orientation.signs 5 0x92a5a2919521a1902190))).map Grid.toRows)
private def box5620_9_gram10_run8 : Option (Grid 12) := box5620_9_gram10_run8Rows.map Grid.ofRows
private theorem box5620_9_gram10_run8_eq : (box5620_9_gram10_run0.bind (run row5620Orientation.signs 5 0x92a5a2919521a1902190)) = box5620_9_gram10_run8 := by decide +kernel

private theorem box5620_9_gram10_run : box5620_9_gram9_left.bind (run row5620Orientation.signs 13 0x92a5a2919521a1902190512051a9a09250626091926190312190) = box5620_9_gram10_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x92a5a2919521a1902190512051a9a09250626091926190312190 box5620_9_gram10_run0_eq (box5620_9_gram10_run8_eq)

def box5620_9_gram10 : Tree 12 := .close 13 0x92a5a2919521a1902190512051a9a09250626091926190312190
private theorem box5620_9_gram10_checked : box5620_9_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram10_run (by decide +kernel)

private def box5620_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram9_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram11_run0 : Option (Grid 12) := box5620_9_gram11_run0Rows.map Grid.ofRows
private theorem box5620_9_gram11_run0_eq : (box5620_9_gram9_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram11_run0 := by decide +kernel

private theorem box5620_9_gram11_run : box5620_9_gram9_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram11_run0 :=
  box5620_9_gram11_run0_eq

def box5620_9_gram11 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram11_checked : box5620_9_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram11_run (by decide +kernel)

def box5620_9_gram9 : Tree 12 := .split 9 0x6173904340314391a193a397769371939063 1 9 (40391612073583) box5620_9_gram10 box5620_9_gram11
private theorem box5620_9_gram9_checked : box5620_9_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram9_run box5620_9_gram9_left_eq box5620_9_gram9_right_eq box5620_9_gram10_checked box5620_9_gram11_checked

def box5620_9_gram7 : Tree 12 := .split 0 0x0 3 9 (-187769413898027) box5620_9_gram8 box5620_9_gram9
private theorem box5620_9_gram7_checked : box5620_9_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram7_run box5620_9_gram7_left_eq box5620_9_gram7_right_eq box5620_9_gram8_checked box5620_9_gram9_checked

private theorem box5620_9_gram12_run : box5620_9_gram6_right.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram6_right :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram6_right

private def box5620_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram6_right 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5620_9_gram12_left : Option (Grid 12) := box5620_9_gram12_leftRows.map Grid.ofRows
private theorem box5620_9_gram12_left_eq : splitChild? row5620Orientation.signs box5620_9_gram6_right 0 0 3 9 (-187769413898027) false = box5620_9_gram12_left := by decide +kernel

private def box5620_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram6_right 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5620_9_gram12_right : Option (Grid 12) := box5620_9_gram12_rightRows.map Grid.ofRows
private theorem box5620_9_gram12_right_eq : splitChild? row5620Orientation.signs box5620_9_gram6_right 0 0 3 9 (-187769413898027) true = box5620_9_gram12_right := by decide +kernel

private def box5620_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram12_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram13_run0 : Option (Grid 12) := box5620_9_gram13_run0Rows.map Grid.ofRows
private theorem box5620_9_gram13_run0_eq : (box5620_9_gram12_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram13_run0 := by decide +kernel

private theorem box5620_9_gram13_run : box5620_9_gram12_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram13_run0 :=
  box5620_9_gram13_run0_eq

def box5620_9_gram13 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram13_checked : box5620_9_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram13_run (by decide +kernel)

private def box5620_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram12_right.bind (run row5620Orientation.signs 8 0x90434031a1764391a19391737163a697a39776939063))).map Grid.toRows)
private def box5620_9_gram14_run0 : Option (Grid 12) := box5620_9_gram14_run0Rows.map Grid.ofRows
private theorem box5620_9_gram14_run0_eq : (box5620_9_gram12_right.bind (run row5620Orientation.signs 8 0x90434031a1764391a19391737163a697a39776939063)) = box5620_9_gram14_run0 := by decide +kernel

private def box5620_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram14_run0.bind (run row5620Orientation.signs 3 0x90434031a176))).map Grid.toRows)
private def box5620_9_gram14_run8 : Option (Grid 12) := box5620_9_gram14_run8Rows.map Grid.ofRows
private theorem box5620_9_gram14_run8_eq : (box5620_9_gram14_run0.bind (run row5620Orientation.signs 3 0x90434031a176)) = box5620_9_gram14_run8 := by decide +kernel

private theorem box5620_9_gram14_run : box5620_9_gram12_right.bind (run row5620Orientation.signs 11 0x90434031a1764391a19391737163a697a39776939063) = box5620_9_gram14_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x90434031a1764391a19391737163a697a39776939063 box5620_9_gram14_run0_eq (box5620_9_gram14_run8_eq)

private def box5620_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram14_run8 0 0 1 9 (39755941808520) false).map Grid.toRows)
private def box5620_9_gram14_left : Option (Grid 12) := box5620_9_gram14_leftRows.map Grid.ofRows
private theorem box5620_9_gram14_left_eq : splitChild? row5620Orientation.signs box5620_9_gram14_run8 0 0 1 9 (39755941808520) false = box5620_9_gram14_left := by decide +kernel

private def box5620_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram14_run8 0 0 1 9 (39755941808520) true).map Grid.toRows)
private def box5620_9_gram14_right : Option (Grid 12) := box5620_9_gram14_rightRows.map Grid.ofRows
private theorem box5620_9_gram14_right_eq : splitChild? row5620Orientation.signs box5620_9_gram14_run8 0 0 1 9 (39755941808520) true = box5620_9_gram14_right := by decide +kernel

private def box5620_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram14_left.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a0925062a6914391a2916091926190312190))).map Grid.toRows)
private def box5620_9_gram15_run0 : Option (Grid 12) := box5620_9_gram15_run0Rows.map Grid.ofRows
private theorem box5620_9_gram15_run0_eq : (box5620_9_gram14_left.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a0925062a6914391a2916091926190312190)) = box5620_9_gram15_run0 := by decide +kernel

private def box5620_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram15_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a092))).map Grid.toRows)
private def box5620_9_gram15_run8 : Option (Grid 12) := box5620_9_gram15_run8Rows.map Grid.ofRows
private theorem box5620_9_gram15_run8_eq : (box5620_9_gram15_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a092)) = box5620_9_gram15_run8 := by decide +kernel

private def box5620_9_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram15_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291926140319521))).map Grid.toRows)
private def box5620_9_gram15_run16 : Option (Grid 12) := box5620_9_gram15_run16Rows.map Grid.ofRows
private theorem box5620_9_gram15_run16_eq : (box5620_9_gram15_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a291926140319521)) = box5620_9_gram15_run16 := by decide +kernel

private theorem box5620_9_gram15_run : box5620_9_gram14_left.bind (run row5620Orientation.signs 24 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a0925062a6914391a2916091926190312190) = box5620_9_gram15_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a0925062a6914391a2916091926190312190 box5620_9_gram15_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a092 box5620_9_gram15_run8_eq (box5620_9_gram15_run16_eq))

def box5620_9_gram15 : Tree 12 := .close 24 0x90a5904350a2a092a2919261403195212190512051a9a097a176a29595a2a0925062a6914391a2916091926190312190
private theorem box5620_9_gram15_checked : box5620_9_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram15_run (by decide +kernel)

private def box5620_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram14_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram16_run0 : Option (Grid 12) := box5620_9_gram16_run0Rows.map Grid.ofRows
private theorem box5620_9_gram16_run0_eq : (box5620_9_gram14_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram16_run0 := by decide +kernel

private theorem box5620_9_gram16_run : box5620_9_gram14_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram16_run0 :=
  box5620_9_gram16_run0_eq

def box5620_9_gram16 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram16_checked : box5620_9_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram16_run (by decide +kernel)

def box5620_9_gram14 : Tree 12 := .split 11 0x90434031a1764391a19391737163a697a39776939063 1 9 (39755941808520) box5620_9_gram15 box5620_9_gram16
private theorem box5620_9_gram14_checked : box5620_9_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram14_run box5620_9_gram14_left_eq box5620_9_gram14_right_eq box5620_9_gram15_checked box5620_9_gram16_checked

def box5620_9_gram12 : Tree 12 := .split 0 0x0 3 9 (-187769413898027) box5620_9_gram13 box5620_9_gram14
private theorem box5620_9_gram12_checked : box5620_9_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram12_run box5620_9_gram12_left_eq box5620_9_gram12_right_eq box5620_9_gram13_checked box5620_9_gram14_checked

def box5620_9_gram6 : Tree 12 := .split 0 0x0 7 9 (-184461637789601) box5620_9_gram7 box5620_9_gram12
private theorem box5620_9_gram6_checked : box5620_9_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram6_run box5620_9_gram6_left_eq box5620_9_gram6_right_eq box5620_9_gram7_checked box5620_9_gram12_checked

private def box5620_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram5_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
private def box5620_9_gram17_run0 : Option (Grid 12) := box5620_9_gram17_run0Rows.map Grid.ofRows
private theorem box5620_9_gram17_run0_eq : (box5620_9_gram5_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_9_gram17_run0 := by decide +kernel

private theorem box5620_9_gram17_run : box5620_9_gram5_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_9_gram17_run0 :=
  box5620_9_gram17_run0_eq

private def box5620_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram17_run0 0 0 7 9 (-184461637789601) false).map Grid.toRows)
private def box5620_9_gram17_left : Option (Grid 12) := box5620_9_gram17_leftRows.map Grid.ofRows
private theorem box5620_9_gram17_left_eq : splitChild? row5620Orientation.signs box5620_9_gram17_run0 0 0 7 9 (-184461637789601) false = box5620_9_gram17_left := by decide +kernel

private def box5620_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram17_run0 0 0 7 9 (-184461637789601) true).map Grid.toRows)
private def box5620_9_gram17_right : Option (Grid 12) := box5620_9_gram17_rightRows.map Grid.ofRows
private theorem box5620_9_gram17_right_eq : splitChild? row5620Orientation.signs box5620_9_gram17_run0 0 0 7 9 (-184461637789601) true = box5620_9_gram17_right := by decide +kernel

private def box5620_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram17_left.bind (run row5620Orientation.signs 2 0xa193a397))).map Grid.toRows)
private def box5620_9_gram18_run0 : Option (Grid 12) := box5620_9_gram18_run0Rows.map Grid.ofRows
private theorem box5620_9_gram18_run0_eq : (box5620_9_gram17_left.bind (run row5620Orientation.signs 2 0xa193a397)) = box5620_9_gram18_run0 := by decide +kernel

private theorem box5620_9_gram18_run : box5620_9_gram17_left.bind (run row5620Orientation.signs 2 0xa193a397) = box5620_9_gram18_run0 :=
  box5620_9_gram18_run0_eq

private def box5620_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram18_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram18_left : Option (Grid 12) := box5620_9_gram18_leftRows.map Grid.ofRows
private theorem box5620_9_gram18_left_eq : splitChild? row5620Orientation.signs box5620_9_gram18_run0 0 0 1 9 (44353861350717) false = box5620_9_gram18_left := by decide +kernel

private def box5620_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram18_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram18_right : Option (Grid 12) := box5620_9_gram18_rightRows.map Grid.ofRows
private theorem box5620_9_gram18_right_eq : splitChild? row5620Orientation.signs box5620_9_gram18_run0 0 0 1 9 (44353861350717) true = box5620_9_gram18_right := by decide +kernel

private def box5620_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram18_left.bind (run row5620Orientation.signs 2 0xa1949261))).map Grid.toRows)
private def box5620_9_gram19_run0 : Option (Grid 12) := box5620_9_gram19_run0Rows.map Grid.ofRows
private theorem box5620_9_gram19_run0_eq : (box5620_9_gram18_left.bind (run row5620Orientation.signs 2 0xa1949261)) = box5620_9_gram19_run0 := by decide +kernel

private theorem box5620_9_gram19_run : box5620_9_gram18_left.bind (run row5620Orientation.signs 2 0xa1949261) = box5620_9_gram19_run0 :=
  box5620_9_gram19_run0_eq

private def box5620_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram19_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram19_left : Option (Grid 12) := box5620_9_gram19_leftRows.map Grid.ofRows
private theorem box5620_9_gram19_left_eq : splitChild? row5620Orientation.signs box5620_9_gram19_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram19_left := by decide +kernel

private def box5620_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram19_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram19_right : Option (Grid 12) := box5620_9_gram19_rightRows.map Grid.ofRows
private theorem box5620_9_gram19_right_eq : splitChild? row5620Orientation.signs box5620_9_gram19_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram19_right := by decide +kernel

private def box5620_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram19_left.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031219074a98396a2939063984381434391))).map Grid.toRows)
private def box5620_9_gram20_run0 : Option (Grid 12) := box5620_9_gram20_run0Rows.map Grid.ofRows
private theorem box5620_9_gram20_run0_eq : (box5620_9_gram19_left.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031219074a98396a2939063984381434391)) = box5620_9_gram20_run0 := by decide +kernel

private def box5620_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run0.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031))).map Grid.toRows)
private def box5620_9_gram20_run8 : Option (Grid 12) := box5620_9_gram20_run8Rows.map Grid.ofRows
private theorem box5620_9_gram20_run8_eq : (box5620_9_gram20_run0.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031)) = box5620_9_gram20_run8 := by decide +kernel

private def box5620_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run8.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295))).map Grid.toRows)
private def box5620_9_gram20_run16 : Option (Grid 12) := box5620_9_gram20_run16Rows.map Grid.ofRows
private theorem box5620_9_gram20_run16_eq : (box5620_9_gram20_run8.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295)) = box5620_9_gram20_run16 := by decide +kernel

private def box5620_9_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run16.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a2))).map Grid.toRows)
private def box5620_9_gram20_run24 : Option (Grid 12) := box5620_9_gram20_run24Rows.map Grid.ofRows
private theorem box5620_9_gram20_run24_eq : (box5620_9_gram20_run16.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a2)) = box5620_9_gram20_run24 := by decide +kernel

private def box5620_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run24.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a132603282919261326195214290))).map Grid.toRows)
private def box5620_9_gram20_run32 : Option (Grid 12) := box5620_9_gram20_run32Rows.map Grid.ofRows
private theorem box5620_9_gram20_run32_eq : (box5620_9_gram20_run24.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a132603282919261326195214290)) = box5620_9_gram20_run32 := by decide +kernel

private def box5620_9_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run32.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a26592))).map Grid.toRows)
private def box5620_9_gram20_run40 : Option (Grid 12) := box5620_9_gram20_run40Rows.map Grid.ofRows
private theorem box5620_9_gram20_run40_eq : (box5620_9_gram20_run32.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a26592)) = box5620_9_gram20_run40 := by decide +kernel

private def box5620_9_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run40.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a9))).map Grid.toRows)
private def box5620_9_gram20_run48 : Option (Grid 12) := box5620_9_gram20_run48Rows.map Grid.ofRows
private theorem box5620_9_gram20_run48_eq : (box5620_9_gram20_run40.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a9)) = box5620_9_gram20_run48 := by decide +kernel

private def box5620_9_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram20_run48.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152))).map Grid.toRows)
private def box5620_9_gram20_run56 : Option (Grid 12) := box5620_9_gram20_run56Rows.map Grid.ofRows
private theorem box5620_9_gram20_run56_eq : (box5620_9_gram20_run48.bind (run row5620Orientation.signs 8 0x21a992a5a194a293a253a4925362a152)) = box5620_9_gram20_run56 := by decide +kernel

private theorem box5620_9_gram20_run : box5620_9_gram19_left.bind (run row5620Orientation.signs 64 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031219074a98396a2939063984381434391) = box5620_9_gram20_run56 :=
  run_from_eq row5620Orientation.signs 8 56 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031219074a98396a2939063984381434391 box5620_9_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 48 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031 box5620_9_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 40 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295 box5620_9_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 32 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a2 box5620_9_gram20_run24_eq (run_from_eq row5620Orientation.signs 8 24 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a132603282919261326195214290 box5620_9_gram20_run32_eq (run_from_eq row5620Orientation.signs 8 16 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a26592 box5620_9_gram20_run40_eq (run_from_eq row5620Orientation.signs 8 8 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a9 box5620_9_gram20_run48_eq (box5620_9_gram20_run56_eq)))))))

def box5620_9_gram20 : Tree 12 := .close 64 0x21a992a5a194a293a253a4925362a152926195216521219042705120321053a972a951a9a295a2934283906395a265925062a13260328291926132619521429021905120321051a9a295a293906395a25062a13260329261326121903210a295a293748395a265924291926132614031219074a98396a2939063984381434391
private theorem box5620_9_gram20_checked : box5620_9_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram20_run (by decide +kernel)

private def box5620_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram19_right.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a2935062a132603232912130a3973296))).map Grid.toRows)
private def box5620_9_gram21_run0 : Option (Grid 12) := box5620_9_gram21_run0Rows.map Grid.ofRows
private theorem box5620_9_gram21_run0_eq : (box5620_9_gram19_right.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a2935062a132603232912130a3973296)) = box5620_9_gram21_run0 := by decide +kernel

private def box5620_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram21_run0.bind (run row5620Orientation.signs 5 0x92a595212130512051a9))).map Grid.toRows)
private def box5620_9_gram21_run8 : Option (Grid 12) := box5620_9_gram21_run8Rows.map Grid.ofRows
private theorem box5620_9_gram21_run8_eq : (box5620_9_gram21_run0.bind (run row5620Orientation.signs 5 0x92a595212130512051a9)) = box5620_9_gram21_run8 := by decide +kernel

private theorem box5620_9_gram21_run : box5620_9_gram19_right.bind (run row5620Orientation.signs 13 0x92a595212130512051a9a2935062a132603232912130a3973296) = box5620_9_gram21_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x92a595212130512051a9a2935062a132603232912130a3973296 box5620_9_gram21_run0_eq (box5620_9_gram21_run8_eq)

def box5620_9_gram21 : Tree 12 := .close 13 0x92a595212130512051a9a2935062a132603232912130a3973296
private theorem box5620_9_gram21_checked : box5620_9_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram21_run (by decide +kernel)

def box5620_9_gram19 : Tree 12 := .split 2 0xa1949261 3 9 (-148343757278399) box5620_9_gram20 box5620_9_gram21
private theorem box5620_9_gram19_checked : box5620_9_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram19_run box5620_9_gram19_left_eq box5620_9_gram19_right_eq box5620_9_gram20_checked box5620_9_gram21_checked

private theorem box5620_9_gram22_run : box5620_9_gram18_right.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram18_right :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram18_right

private def box5620_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram18_right 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram22_left : Option (Grid 12) := box5620_9_gram22_leftRows.map Grid.ofRows
private theorem box5620_9_gram22_left_eq : splitChild? row5620Orientation.signs box5620_9_gram18_right 0 0 3 9 (-148343757278399) false = box5620_9_gram22_left := by decide +kernel

private def box5620_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram18_right 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram22_right : Option (Grid 12) := box5620_9_gram22_rightRows.map Grid.ofRows
private theorem box5620_9_gram22_right_eq : splitChild? row5620Orientation.signs box5620_9_gram18_right 0 0 3 9 (-148343757278399) true = box5620_9_gram22_right := by decide +kernel

private def box5620_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram22_left.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a4928291429198414290219081308396329692868062829198418130321080438062829140918031219083968194a493a2939063984343919031))).map Grid.toRows)
private def box5620_9_gram23_run0 : Option (Grid 12) := box5620_9_gram23_run0Rows.map Grid.ofRows
private theorem box5620_9_gram23_run0_eq : (box5620_9_gram22_left.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a4928291429198414290219081308396329692868062829198418130321080438062829140918031219083968194a493a2939063984343919031)) = box5620_9_gram23_run0 := by decide +kernel

private def box5620_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram23_run0.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a49282914291984142902190813083963296928680628291984181303210804380628291409180312190))).map Grid.toRows)
private def box5620_9_gram23_run8 : Option (Grid 12) := box5620_9_gram23_run8Rows.map Grid.ofRows
private theorem box5620_9_gram23_run8_eq : (box5620_9_gram23_run0.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a49282914291984142902190813083963296928680628291984181303210804380628291409180312190)) = box5620_9_gram23_run8 := by decide +kernel

private def box5620_9_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram23_run8.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a492829142919841429021908130839632969286806282919841))).map Grid.toRows)
private def box5620_9_gram23_run16 : Option (Grid 12) := box5620_9_gram23_run16Rows.map Grid.ofRows
private theorem box5620_9_gram23_run16_eq : (box5620_9_gram23_run8.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a492829142919841429021908130839632969286806282919841)) = box5620_9_gram23_run16 := by decide +kernel

private def box5620_9_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram23_run16.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a4928291429198414290))).map Grid.toRows)
private def box5620_9_gram23_run24 : Option (Grid 12) := box5620_9_gram23_run24Rows.map Grid.ofRows
private theorem box5620_9_gram23_run24_eq : (box5620_9_gram23_run16.bind (run row5620Orientation.signs 8 0x321032a99286a295a2942194428395a2a4928291429198414290)) = box5620_9_gram23_run24 := by decide +kernel

private def box5620_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram23_run24.bind (run row5620Orientation.signs 5 0x321032a99286a295a294))).map Grid.toRows)
private def box5620_9_gram23_run32 : Option (Grid 12) := box5620_9_gram23_run32Rows.map Grid.ofRows
private theorem box5620_9_gram23_run32_eq : (box5620_9_gram23_run24.bind (run row5620Orientation.signs 5 0x321032a99286a295a294)) = box5620_9_gram23_run32 := by decide +kernel

private theorem box5620_9_gram23_run : box5620_9_gram22_left.bind (run row5620Orientation.signs 37 0x321032a99286a295a2942194428395a2a4928291429198414290219081308396329692868062829198418130321080438062829140918031219083968194a493a2939063984343919031) = box5620_9_gram23_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x321032a99286a295a2942194428395a2a4928291429198414290219081308396329692868062829198418130321080438062829140918031219083968194a493a2939063984343919031 box5620_9_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x321032a99286a295a2942194428395a2a49282914291984142902190813083963296928680628291984181303210804380628291409180312190 box5620_9_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a99286a295a2942194428395a2a492829142919841429021908130839632969286806282919841 box5620_9_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a99286a295a2942194428395a2a4928291429198414290 box5620_9_gram23_run24_eq (box5620_9_gram23_run32_eq))))

def box5620_9_gram23 : Tree 12 := .close 37 0x321032a99286a295a2942194428395a2a4928291429198414290219081308396329692868062829198418130321080438062829140918031219083968194a493a2939063984343919031
private theorem box5620_9_gram23_checked : box5620_9_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram23_run (by decide +kernel)

private def box5620_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram22_right.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a29381625062983260328291213032108194983282912130a39732968194))).map Grid.toRows)
private def box5620_9_gram24_run0 : Option (Grid 12) := box5620_9_gram24_run0Rows.map Grid.ofRows
private theorem box5620_9_gram24_run0_eq : (box5620_9_gram22_right.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a29381625062983260328291213032108194983282912130a39732968194)) = box5620_9_gram24_run0 := by decide +kernel

private def box5620_9_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a293816250629832603282912130))).map Grid.toRows)
private def box5620_9_gram24_run8 : Option (Grid 12) := box5620_9_gram24_run8Rows.map Grid.ofRows
private theorem box5620_9_gram24_run8_eq : (box5620_9_gram24_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a293816250629832603282912130)) = box5620_9_gram24_run8 := by decide +kernel

private def box5620_9_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a2816298328291984181628291984121303210))).map Grid.toRows)
private def box5620_9_gram24_run16 : Option (Grid 12) := box5620_9_gram24_run16Rows.map Grid.ofRows
private theorem box5620_9_gram24_run16_eq : (box5620_9_gram24_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a2816298328291984181628291984121303210)) = box5620_9_gram24_run16 := by decide +kernel

private def box5620_9_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162))).map Grid.toRows)
private def box5620_9_gram24_run24 : Option (Grid 12) := box5620_9_gram24_run24Rows.map Grid.ofRows
private theorem box5620_9_gram24_run24_eq : (box5620_9_gram24_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162)) = box5620_9_gram24_run24 := by decide +kernel

private def box5620_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a1328291))).map Grid.toRows)
private def box5620_9_gram24_run32 : Option (Grid 12) := box5620_9_gram24_run32Rows.map Grid.ofRows
private theorem box5620_9_gram24_run32_eq : (box5620_9_gram24_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a1328291)) = box5620_9_gram24_run32 := by decide +kernel

private def box5620_9_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run32.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9))).map Grid.toRows)
private def box5620_9_gram24_run40 : Option (Grid 12) := box5620_9_gram24_run40Rows.map Grid.ofRows
private theorem box5620_9_gram24_run40_eq : (box5620_9_gram24_run32.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9)) = box5620_9_gram24_run40 := by decide +kernel

private def box5620_9_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run40.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132))).map Grid.toRows)
private def box5620_9_gram24_run48 : Option (Grid 12) := box5620_9_gram24_run48Rows.map Grid.ofRows
private theorem box5620_9_gram24_run48_eq : (box5620_9_gram24_run40.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132)) = box5620_9_gram24_run48 := by decide +kernel

private def box5620_9_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram24_run48.bind (run row5620Orientation.signs 4 0x92a5a29395212130))).map Grid.toRows)
private def box5620_9_gram24_run56 : Option (Grid 12) := box5620_9_gram24_run56Rows.map Grid.ofRows
private theorem box5620_9_gram24_run56_eq : (box5620_9_gram24_run48.bind (run row5620Orientation.signs 4 0x92a5a29395212130)) = box5620_9_gram24_run56 := by decide +kernel

private theorem box5620_9_gram24_run : box5620_9_gram22_right.bind (run row5620Orientation.signs 60 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a29381625062983260328291213032108194983282912130a39732968194) = box5620_9_gram24_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a29381625062983260328291213032108194983282912130a39732968194 box5620_9_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 44 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a293816250629832603282912130 box5620_9_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 36 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a2816298328291984181628291984121303210 box5620_9_gram24_run16_eq (run_from_eq row5620Orientation.signs 8 28 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162 box5620_9_gram24_run24_eq (run_from_eq row5620Orientation.signs 8 20 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a1328291 box5620_9_gram24_run32_eq (run_from_eq row5620Orientation.signs 8 12 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9 box5620_9_gram24_run40_eq (run_from_eq row5620Orientation.signs 8 4 0x92a5a293952121305120321051a93296928650629832a132 box5620_9_gram24_run48_eq (box5620_9_gram24_run56_eq)))))))

def box5620_9_gram24 : Tree 12 := .close 60 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9329692868194659281629832a13282919841213032969286a295819495a28162983282919841816282919841213032108194a29381625062983260328291213032108194983282912130a39732968194
private theorem box5620_9_gram24_checked : box5620_9_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram24_run (by decide +kernel)

def box5620_9_gram22 : Tree 12 := .split 0 0x0 3 9 (-148343757278399) box5620_9_gram23 box5620_9_gram24
private theorem box5620_9_gram22_checked : box5620_9_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram22_run box5620_9_gram22_left_eq box5620_9_gram22_right_eq box5620_9_gram23_checked box5620_9_gram24_checked

def box5620_9_gram18 : Tree 12 := .split 2 0xa193a397 1 9 (44353861350717) box5620_9_gram19 box5620_9_gram22
private theorem box5620_9_gram18_checked : box5620_9_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram18_run box5620_9_gram18_left_eq box5620_9_gram18_right_eq box5620_9_gram19_checked box5620_9_gram22_checked

private def box5620_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram17_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_9_gram25_run0 : Option (Grid 12) := box5620_9_gram25_run0Rows.map Grid.ofRows
private theorem box5620_9_gram25_run0_eq : (box5620_9_gram17_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_9_gram25_run0 := by decide +kernel

private theorem box5620_9_gram25_run : box5620_9_gram17_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_9_gram25_run0 :=
  box5620_9_gram25_run0_eq

private def box5620_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram25_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram25_left : Option (Grid 12) := box5620_9_gram25_leftRows.map Grid.ofRows
private theorem box5620_9_gram25_left_eq : splitChild? row5620Orientation.signs box5620_9_gram25_run0 0 0 1 9 (44353861350717) false = box5620_9_gram25_left := by decide +kernel

private def box5620_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram25_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram25_right : Option (Grid 12) := box5620_9_gram25_rightRows.map Grid.ofRows
private theorem box5620_9_gram25_right_eq : splitChild? row5620Orientation.signs box5620_9_gram25_run0 0 0 1 9 (44353861350717) true = box5620_9_gram25_right := by decide +kernel

private def box5620_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram25_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_9_gram26_run0 : Option (Grid 12) := box5620_9_gram26_run0Rows.map Grid.ofRows
private theorem box5620_9_gram26_run0_eq : (box5620_9_gram25_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_9_gram26_run0 := by decide +kernel

private theorem box5620_9_gram26_run : box5620_9_gram25_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_9_gram26_run0 :=
  box5620_9_gram26_run0_eq

private def box5620_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram26_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram26_left : Option (Grid 12) := box5620_9_gram26_leftRows.map Grid.ofRows
private theorem box5620_9_gram26_left_eq : splitChild? row5620Orientation.signs box5620_9_gram26_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram26_left := by decide +kernel

private def box5620_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram26_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram26_right : Option (Grid 12) := box5620_9_gram26_rightRows.map Grid.ofRows
private theorem box5620_9_gram26_right_eq : splitChild? row5620Orientation.signs box5620_9_gram26_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram26_right := by decide +kernel

private def box5620_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram26_left.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a2937163926132612190a6977693a1939063))).map Grid.toRows)
private def box5620_9_gram27_run0 : Option (Grid 12) := box5620_9_gram27_run0Rows.map Grid.ofRows
private theorem box5620_9_gram27_run0_eq : (box5620_9_gram26_left.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a2937163926132612190a6977693a1939063)) = box5620_9_gram27_run0 := by decide +kernel

private def box5620_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run0.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a293))).map Grid.toRows)
private def box5620_9_gram27_run8 : Option (Grid 12) := box5620_9_gram27_run8Rows.map Grid.ofRows
private theorem box5620_9_gram27_run8_eq : (box5620_9_gram27_run0.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a293)) = box5620_9_gram27_run8 := by decide +kernel

private def box5620_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run8.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a2))).map Grid.toRows)
private def box5620_9_gram27_run16 : Option (Grid 12) := box5620_9_gram27_run16Rows.map Grid.ofRows
private theorem box5620_9_gram27_run16_eq : (box5620_9_gram27_run8.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a2)) = box5620_9_gram27_run16 := by decide +kernel

private def box5620_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run16.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a291926132619521))).map Grid.toRows)
private def box5620_9_gram27_run24 : Option (Grid 12) := box5620_9_gram27_run24Rows.map Grid.ofRows
private theorem box5620_9_gram27_run24_eq : (box5620_9_gram27_run16.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a291926132619521)) = box5620_9_gram27_run24 := by decide +kernel

private def box5620_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run24.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a295))).map Grid.toRows)
private def box5620_9_gram27_run32 : Option (Grid 12) := box5620_9_gram27_run32Rows.map Grid.ofRows
private theorem box5620_9_gram27_run32_eq : (box5620_9_gram27_run24.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a295)) = box5620_9_gram27_run32 := by decide +kernel

private def box5620_9_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run32.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a132))).map Grid.toRows)
private def box5620_9_gram27_run40 : Option (Grid 12) := box5620_9_gram27_run40Rows.map Grid.ofRows
private theorem box5620_9_gram27_run40_eq : (box5620_9_gram27_run32.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a132)) = box5620_9_gram27_run40 := by decide +kernel

private def box5620_9_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run40.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a29192619521652151203210))).map Grid.toRows)
private def box5620_9_gram27_run48 : Option (Grid 12) := box5620_9_gram27_run48Rows.map Grid.ofRows
private theorem box5620_9_gram27_run48_eq : (box5620_9_gram27_run40.bind (run row5620Orientation.signs 8 0x21a992a5a253a1725362a152a29192619521652151203210)) = box5620_9_gram27_run48 := by decide +kernel

private def box5620_9_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram27_run48.bind (run row5620Orientation.signs 4 0x21a992a5a253a172))).map Grid.toRows)
private def box5620_9_gram27_run56 : Option (Grid 12) := box5620_9_gram27_run56Rows.map Grid.ofRows
private theorem box5620_9_gram27_run56_eq : (box5620_9_gram27_run48.bind (run row5620Orientation.signs 4 0x21a992a5a253a172)) = box5620_9_gram27_run56 := by decide +kernel

private theorem box5620_9_gram27_run : box5620_9_gram26_left.bind (run row5620Orientation.signs 60 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a2937163926132612190a6977693a1939063) = box5620_9_gram27_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a2937163926132612190a6977693a1939063 box5620_9_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 44 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a293 box5620_9_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 36 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a2 box5620_9_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 28 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a291926132619521 box5620_9_gram27_run24_eq (run_from_eq row5620Orientation.signs 8 20 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a295 box5620_9_gram27_run32_eq (run_from_eq row5620Orientation.signs 8 12 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a132 box5620_9_gram27_run40_eq (run_from_eq row5620Orientation.signs 8 4 0x21a992a5a253a1725362a152a29192619521652151203210 box5620_9_gram27_run48_eq (box5620_9_gram27_run56_eq)))))))

def box5620_9_gram27 : Tree 12 := .close 60 0x21a992a5a253a1725362a152a2919261952165215120321053a972a951a9a29595a265925062a1326032a291952121905120321051a9a29595a25062a1326032a29192613261952121905120321051a9a2957293906395a265925062a132603221903210a176a2937163926132612190a6977693a1939063
private theorem box5620_9_gram27_checked : box5620_9_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram27_run (by decide +kernel)

private def box5620_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram26_right.bind (run row5620Orientation.signs 8 0x92a5a293926195212130512051a95062a132603232912130a3973296a193))).map Grid.toRows)
private def box5620_9_gram28_run0 : Option (Grid 12) := box5620_9_gram28_run0Rows.map Grid.ofRows
private theorem box5620_9_gram28_run0_eq : (box5620_9_gram26_right.bind (run row5620Orientation.signs 8 0x92a5a293926195212130512051a95062a132603232912130a3973296a193)) = box5620_9_gram28_run0 := by decide +kernel

private def box5620_9_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram28_run0.bind (run row5620Orientation.signs 7 0x92a5a293926195212130512051a9))).map Grid.toRows)
private def box5620_9_gram28_run8 : Option (Grid 12) := box5620_9_gram28_run8Rows.map Grid.ofRows
private theorem box5620_9_gram28_run8_eq : (box5620_9_gram28_run0.bind (run row5620Orientation.signs 7 0x92a5a293926195212130512051a9)) = box5620_9_gram28_run8 := by decide +kernel

private theorem box5620_9_gram28_run : box5620_9_gram26_right.bind (run row5620Orientation.signs 15 0x92a5a293926195212130512051a95062a132603232912130a3973296a193) = box5620_9_gram28_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x92a5a293926195212130512051a95062a132603232912130a3973296a193 box5620_9_gram28_run0_eq (box5620_9_gram28_run8_eq)

def box5620_9_gram28 : Tree 12 := .close 15 0x92a5a293926195212130512051a95062a132603232912130a3973296a193
private theorem box5620_9_gram28_checked : box5620_9_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram28_run (by decide +kernel)

def box5620_9_gram26 : Tree 12 := .split 1 0x9261 3 9 (-148343757278399) box5620_9_gram27 box5620_9_gram28
private theorem box5620_9_gram26_checked : box5620_9_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram26_run box5620_9_gram26_left_eq box5620_9_gram26_right_eq box5620_9_gram27_checked box5620_9_gram28_checked

private def box5620_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram25_right.bind (run row5620Orientation.signs 1 0xa193))).map Grid.toRows)
private def box5620_9_gram29_run0 : Option (Grid 12) := box5620_9_gram29_run0Rows.map Grid.ofRows
private theorem box5620_9_gram29_run0_eq : (box5620_9_gram25_right.bind (run row5620Orientation.signs 1 0xa193)) = box5620_9_gram29_run0 := by decide +kernel

private theorem box5620_9_gram29_run : box5620_9_gram25_right.bind (run row5620Orientation.signs 1 0xa193) = box5620_9_gram29_run0 :=
  box5620_9_gram29_run0_eq

private def box5620_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram29_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram29_left : Option (Grid 12) := box5620_9_gram29_leftRows.map Grid.ofRows
private theorem box5620_9_gram29_left_eq : splitChild? row5620Orientation.signs box5620_9_gram29_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram29_left := by decide +kernel

private def box5620_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram29_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram29_right : Option (Grid 12) := box5620_9_gram29_rightRows.map Grid.ofRows
private theorem box5620_9_gram29_right_eq : splitChild? row5620Orientation.signs box5620_9_gram29_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram29_right := by decide +kernel

private def box5620_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram29_left.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a69783968194769371939063984343919031))).map Grid.toRows)
private def box5620_9_gram30_run0 : Option (Grid 12) := box5620_9_gram30_run0Rows.map Grid.ofRows
private theorem box5620_9_gram30_run0_eq : (box5620_9_gram29_left.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a69783968194769371939063984343919031)) = box5620_9_gram30_run0 := by decide +kernel

private def box5620_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram30_run0.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a697))).map Grid.toRows)
private def box5620_9_gram30_run8 : Option (Grid 12) := box5620_9_gram30_run8Rows.map Grid.ofRows
private theorem box5620_9_gram30_run8_eq : (box5620_9_gram30_run0.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a697)) = box5620_9_gram30_run8 := by decide +kernel

private def box5620_9_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram30_run8.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a176))).map Grid.toRows)
private def box5620_9_gram30_run16 : Option (Grid 12) := box5620_9_gram30_run16Rows.map Grid.ofRows
private theorem box5620_9_gram30_run16_eq : (box5620_9_gram30_run8.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a176)) = box5620_9_gram30_run16 := by decide +kernel

private def box5620_9_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram30_run16.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a295))).map Grid.toRows)
private def box5620_9_gram30_run24 : Option (Grid 12) := box5620_9_gram30_run24Rows.map Grid.ofRows
private theorem box5620_9_gram30_run24_eq : (box5620_9_gram30_run16.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a295)) = box5620_9_gram30_run24 := by decide +kernel

private def box5620_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram30_run24.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a291829142919841))).map Grid.toRows)
private def box5620_9_gram30_run32 : Option (Grid 12) := box5620_9_gram30_run32Rows.map Grid.ofRows
private theorem box5620_9_gram30_run32_eq : (box5620_9_gram30_run24.bind (run row5620Orientation.signs 8 0x321032a9a2979286a29521947293428395a2a291829142919841)) = box5620_9_gram30_run32 := by decide +kernel

private def box5620_9_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram30_run32.bind (run row5620Orientation.signs 5 0x321032a9a2979286a295))).map Grid.toRows)
private def box5620_9_gram30_run40 : Option (Grid 12) := box5620_9_gram30_run40Rows.map Grid.ofRows
private theorem box5620_9_gram30_run40_eq : (box5620_9_gram30_run32.bind (run row5620Orientation.signs 5 0x321032a9a2979286a295)) = box5620_9_gram30_run40 := by decide +kernel

private theorem box5620_9_gram30_run : box5620_9_gram29_left.bind (run row5620Orientation.signs 45 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a69783968194769371939063984343919031) = box5620_9_gram30_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a69783968194769371939063984343919031 box5620_9_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a697 box5620_9_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a176 box5620_9_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a295 box5620_9_gram30_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a9a2979286a29521947293428395a2a291829142919841 box5620_9_gram30_run32_eq (box5620_9_gram30_run40_eq)))))

def box5620_9_gram30 : Tree 12 := .close 45 0x321032a9a2979286a29521947293428395a2a29182914291984142902190813072a9839632969286a29595a28062a2918291984181303210a1767163804380628291409180312190a69783968194769371939063984343919031
private theorem box5620_9_gram30_checked : box5620_9_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram30_run (by decide +kernel)

private def box5620_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram29_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693a293716398322130a397329676938293))).map Grid.toRows)
private def box5620_9_gram31_run0 : Option (Grid 12) := box5620_9_gram31_run0Rows.map Grid.ofRows
private theorem box5620_9_gram31_run0_eq : (box5620_9_gram29_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693a293716398322130a397329676938293)) = box5620_9_gram31_run0 := by decide +kernel

private def box5620_9_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run0.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693))).map Grid.toRows)
private def box5620_9_gram31_run8 : Option (Grid 12) := box5620_9_gram31_run8Rows.map Grid.ofRows
private theorem box5620_9_gram31_run8_eq : (box5620_9_gram31_run0.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693)) = box5620_9_gram31_run8 := by decide +kernel

private def box5620_9_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run8.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a2))).map Grid.toRows)
private def box5620_9_gram31_run16 : Option (Grid 12) := box5620_9_gram31_run16Rows.map Grid.ofRows
private theorem box5620_9_gram31_run16_eq : (box5620_9_gram31_run8.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a2)) = box5620_9_gram31_run16 := by decide +kernel

private def box5620_9_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run16.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a28162506298326032))).map Grid.toRows)
private def box5620_9_gram31_run24 : Option (Grid 12) := box5620_9_gram31_run24Rows.map Grid.ofRows
private theorem box5620_9_gram31_run24_eq : (box5620_9_gram31_run16.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a28162506298326032)) = box5620_9_gram31_run24 := by decide +kernel

private def box5620_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run24.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210))).map Grid.toRows)
private def box5620_9_gram31_run32 : Option (Grid 12) := box5620_9_gram31_run32Rows.map Grid.ofRows
private theorem box5620_9_gram31_run32_eq : (box5620_9_gram31_run24.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210)) = box5620_9_gram31_run32 := by decide +kernel

private def box5620_9_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run32.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295))).map Grid.toRows)
private def box5620_9_gram31_run40 : Option (Grid 12) := box5620_9_gram31_run40Rows.map Grid.ofRows
private theorem box5620_9_gram31_run40_eq : (box5620_9_gram31_run32.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295)) = box5620_9_gram31_run40 := by decide +kernel

private def box5620_9_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run40.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a265928162))).map Grid.toRows)
private def box5620_9_gram31_run48 : Option (Grid 12) := box5620_9_gram31_run48Rows.map Grid.ofRows
private theorem box5620_9_gram31_run48_eq : (box5620_9_gram31_run40.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a265928162)) = box5620_9_gram31_run48 := by decide +kernel

private def box5620_9_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run48.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9))).map Grid.toRows)
private def box5620_9_gram31_run56 : Option (Grid 12) := box5620_9_gram31_run56Rows.map Grid.ofRows
private theorem box5620_9_gram31_run56_eq : (box5620_9_gram31_run48.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9)) = box5620_9_gram31_run56 := by decide +kernel

private def box5620_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run56.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132))).map Grid.toRows)
private def box5620_9_gram31_run64 : Option (Grid 12) := box5620_9_gram31_run64Rows.map Grid.ofRows
private theorem box5620_9_gram31_run64_eq : (box5620_9_gram31_run56.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93296928650629832a132)) = box5620_9_gram31_run64 := by decide +kernel

private def box5620_9_gram31_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram31_run64.bind (run row5620Orientation.signs 5 0x329692a5a29395212130))).map Grid.toRows)
private def box5620_9_gram31_run72 : Option (Grid 12) := box5620_9_gram31_run72Rows.map Grid.ofRows
private theorem box5620_9_gram31_run72_eq : (box5620_9_gram31_run64.bind (run row5620Orientation.signs 5 0x329692a5a29395212130)) = box5620_9_gram31_run72 := by decide +kernel

private theorem box5620_9_gram31_run : box5620_9_gram29_right.bind (run row5620Orientation.signs 77 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693a293716398322130a397329676938293) = box5620_9_gram31_run72 :=
  run_from_eq row5620Orientation.signs 8 69 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693a293716398322130a397329676938293 box5620_9_gram31_run0_eq (run_from_eq row5620Orientation.signs 8 61 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693 box5620_9_gram31_run8_eq (run_from_eq row5620Orientation.signs 8 53 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a2 box5620_9_gram31_run16_eq (run_from_eq row5620Orientation.signs 8 45 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a28162506298326032 box5620_9_gram31_run24_eq (run_from_eq row5620Orientation.signs 8 37 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210 box5620_9_gram31_run32_eq (run_from_eq row5620Orientation.signs 8 29 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295 box5620_9_gram31_run40_eq (run_from_eq row5620Orientation.signs 8 21 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a265928162 box5620_9_gram31_run48_eq (run_from_eq row5620Orientation.signs 8 13 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a9 box5620_9_gram31_run56_eq (run_from_eq row5620Orientation.signs 8 5 0x329692a5a293952121305120321051a93296928650629832a132 box5620_9_gram31_run64_eq (box5620_9_gram31_run72_eq)))))))))

def box5620_9_gram31 : Tree 12 := .close 77 0x329692a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a2958194a29395a2659281629832a13282919841213032969286a295819495a2816298328291984121303210a2958194a29395a281625062983260328291984121303210a2958194a29395a281629832829121303210a1768194a693a293716398322130a397329676938293
private theorem box5620_9_gram31_checked : box5620_9_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram31_run (by decide +kernel)

def box5620_9_gram29 : Tree 12 := .split 1 0xa193 3 9 (-148343757278399) box5620_9_gram30 box5620_9_gram31
private theorem box5620_9_gram29_checked : box5620_9_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram29_run box5620_9_gram29_left_eq box5620_9_gram29_right_eq box5620_9_gram30_checked box5620_9_gram31_checked

def box5620_9_gram25 : Tree 12 := .split 1 0xa397 1 9 (44353861350717) box5620_9_gram26 box5620_9_gram29
private theorem box5620_9_gram25_checked : box5620_9_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram25_run box5620_9_gram25_left_eq box5620_9_gram25_right_eq box5620_9_gram26_checked box5620_9_gram29_checked

def box5620_9_gram17 : Tree 12 := .split 1 0x7263 7 9 (-184461637789601) box5620_9_gram18 box5620_9_gram25
private theorem box5620_9_gram17_checked : box5620_9_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram17_run box5620_9_gram17_left_eq box5620_9_gram17_right_eq box5620_9_gram18_checked box5620_9_gram25_checked

def box5620_9_gram5 : Tree 12 := .split 0 0x0 3 9 (-168056585588213) box5620_9_gram6 box5620_9_gram17
private theorem box5620_9_gram5_checked : box5620_9_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram5_run box5620_9_gram5_left_eq box5620_9_gram5_right_eq box5620_9_gram6_checked box5620_9_gram17_checked

private def box5620_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram4_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321))).map Grid.toRows)
private def box5620_9_gram32_run0 : Option (Grid 12) := box5620_9_gram32_run0Rows.map Grid.ofRows
private theorem box5620_9_gram32_run0_eq : (box5620_9_gram4_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321)) = box5620_9_gram32_run0 := by decide +kernel

private def box5620_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram32_run0.bind (run row5620Orientation.signs 8 0x98419821813021303210839621868194806282618031982181302186806282919841))).map Grid.toRows)
private def box5620_9_gram32_run8 : Option (Grid 12) := box5620_9_gram32_run8Rows.map Grid.ofRows
private theorem box5620_9_gram32_run8_eq : (box5620_9_gram32_run0.bind (run row5620Orientation.signs 8 0x98419821813021303210839621868194806282618031982181302186806282919841)) = box5620_9_gram32_run8 := by decide +kernel

private def box5620_9_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram32_run8.bind (run row5620Orientation.signs 8 0x984198218130213032108396218681948062))).map Grid.toRows)
private def box5620_9_gram32_run16 : Option (Grid 12) := box5620_9_gram32_run16Rows.map Grid.ofRows
private theorem box5620_9_gram32_run16_eq : (box5620_9_gram32_run8.bind (run row5620Orientation.signs 8 0x984198218130213032108396218681948062)) = box5620_9_gram32_run16 := by decide +kernel

private def box5620_9_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram32_run16.bind (run row5620Orientation.signs 1 0x9841))).map Grid.toRows)
private def box5620_9_gram32_run24 : Option (Grid 12) := box5620_9_gram32_run24Rows.map Grid.ofRows
private theorem box5620_9_gram32_run24_eq : (box5620_9_gram32_run16.bind (run row5620Orientation.signs 1 0x9841)) = box5620_9_gram32_run24 := by decide +kernel

private theorem box5620_9_gram32_run : box5620_9_gram4_right.bind (run row5620Orientation.signs 25 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321) = box5620_9_gram32_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321 box5620_9_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x98419821813021303210839621868194806282618031982181302186806282919841 box5620_9_gram32_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x984198218130213032108396218681948062 box5620_9_gram32_run16_eq (box5620_9_gram32_run24_eq)))

def box5620_9_gram32 : Tree 12 := .close 25 0x9841982181302130321083962186819480628261803198218130218680628291984180318130806282918031839681949321
private theorem box5620_9_gram32_checked : box5620_9_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram32_run (by decide +kernel)

def box5620_9_gram4 : Tree 12 := .split 0 0x0 1 9 (65390315839521) box5620_9_gram5 box5620_9_gram32
theorem box5620_9_gram4_checked : box5620_9_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram4_run box5620_9_gram4_left_eq box5620_9_gram4_right_eq box5620_9_gram5_checked box5620_9_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
