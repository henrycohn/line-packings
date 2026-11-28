module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_11_gram3_run0 : Option (Grid 11) := box17503_11_gram3_run0Rows.map Grid.ofRows
private theorem box17503_11_gram3_run0_eq : (box17503_11_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_11_gram3_run0 := by decide +kernel

private theorem box17503_11_gram3_run : box17503_11_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_11_gram3_run0 :=
  box17503_11_gram3_run0_eq

private def box17503_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram3_run0 0 0 1 10 (49660330265026) false).map Grid.toRows)
private def box17503_11_gram3_left : Option (Grid 11) := box17503_11_gram3_leftRows.map Grid.ofRows
private theorem box17503_11_gram3_left_eq : splitChild? row17503Orientation.signs box17503_11_gram3_run0 0 0 1 10 (49660330265026) false = box17503_11_gram3_left := by decide +kernel

private def box17503_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram3_run0 0 0 1 10 (49660330265026) true).map Grid.toRows)
private def box17503_11_gram3_right : Option (Grid 11) := box17503_11_gram3_rightRows.map Grid.ofRows
private theorem box17503_11_gram3_right_eq : splitChild? row17503Orientation.signs box17503_11_gram3_run0 0 0 1 10 (49660330265026) true = box17503_11_gram3_right := by decide +kernel

private def box17503_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram3_left.bind (run row17503Orientation.signs 3 0x82a542a1a871))).map Grid.toRows)
private def box17503_11_gram4_run0 : Option (Grid 11) := box17503_11_gram4_run0Rows.map Grid.ofRows
private theorem box17503_11_gram4_run0_eq : (box17503_11_gram3_left.bind (run row17503Orientation.signs 3 0x82a542a1a871)) = box17503_11_gram4_run0 := by decide +kernel

private theorem box17503_11_gram4_run : box17503_11_gram3_left.bind (run row17503Orientation.signs 3 0x82a542a1a871) = box17503_11_gram4_run0 :=
  box17503_11_gram4_run0_eq

private def box17503_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram4_run0 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram4_left : Option (Grid 11) := box17503_11_gram4_leftRows.map Grid.ofRows
private theorem box17503_11_gram4_left_eq : splitChild? row17503Orientation.signs box17503_11_gram4_run0 0 0 1 8 (54068895662763) false = box17503_11_gram4_left := by decide +kernel

private def box17503_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram4_run0 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram4_right : Option (Grid 11) := box17503_11_gram4_rightRows.map Grid.ofRows
private theorem box17503_11_gram4_right_eq : splitChild? row17503Orientation.signs box17503_11_gram4_run0 0 0 1 8 (54068895662763) true = box17503_11_gram4_right := by decide +kernel

private def box17503_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_11_gram5_run0 : Option (Grid 11) := box17503_11_gram5_run0Rows.map Grid.ofRows
private theorem box17503_11_gram5_run0_eq : (box17503_11_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_11_gram5_run0 := by decide +kernel

private theorem box17503_11_gram5_run : box17503_11_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_11_gram5_run0 :=
  box17503_11_gram5_run0_eq

def box17503_11_gram5 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_11_gram5_checked : box17503_11_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram5_run (by decide +kernel)

private def box17503_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram4_right.bind (run row17503Orientation.signs 4 0x4210408184a18031))).map Grid.toRows)
private def box17503_11_gram6_run0 : Option (Grid 11) := box17503_11_gram6_run0Rows.map Grid.ofRows
private theorem box17503_11_gram6_run0_eq : (box17503_11_gram4_right.bind (run row17503Orientation.signs 4 0x4210408184a18031)) = box17503_11_gram6_run0 := by decide +kernel

private theorem box17503_11_gram6_run : box17503_11_gram4_right.bind (run row17503Orientation.signs 4 0x4210408184a18031) = box17503_11_gram6_run0 :=
  box17503_11_gram6_run0_eq

private def box17503_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram6_run0 0 0 8 10 (-152025850456629) false).map Grid.toRows)
private def box17503_11_gram6_left : Option (Grid 11) := box17503_11_gram6_leftRows.map Grid.ofRows
private theorem box17503_11_gram6_left_eq : splitChild? row17503Orientation.signs box17503_11_gram6_run0 0 0 8 10 (-152025850456629) false = box17503_11_gram6_left := by decide +kernel

private def box17503_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram6_run0 0 0 8 10 (-152025850456629) true).map Grid.toRows)
private def box17503_11_gram6_right : Option (Grid 11) := box17503_11_gram6_rightRows.map Grid.ofRows
private theorem box17503_11_gram6_right_eq : splitChild? row17503Orientation.signs box17503_11_gram6_run0 0 0 8 10 (-152025850456629) true = box17503_11_gram6_right := by decide +kernel

private def box17503_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram6_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a821218082a5a28582a1218082a5a285824082a5a28584a1))).map Grid.toRows)
private def box17503_11_gram7_run0 : Option (Grid 11) := box17503_11_gram7_run0Rows.map Grid.ofRows
private theorem box17503_11_gram7_run0_eq : (box17503_11_gram6_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a821218082a5a28582a1218082a5a285824082a5a28584a1)) = box17503_11_gram7_run0 := by decide +kernel

private def box17503_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram7_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a821218082a5a285))).map Grid.toRows)
private def box17503_11_gram7_run8 : Option (Grid 11) := box17503_11_gram7_run8Rows.map Grid.ofRows
private theorem box17503_11_gram7_run8_eq : (box17503_11_gram7_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a981a821218082a5a285)) = box17503_11_gram7_run8 := by decide +kernel

private def box17503_11_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram7_run8.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_11_gram7_run16 : Option (Grid 11) := box17503_11_gram7_run16Rows.map Grid.ofRows
private theorem box17503_11_gram7_run16_eq : (box17503_11_gram7_run8.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_11_gram7_run16 := by decide +kernel

private theorem box17503_11_gram7_run : box17503_11_gram6_left.bind (run row17503Orientation.signs 18 0x9276976297a192a172a1a981a821218082a5a28582a1218082a5a285824082a5a28584a1) = box17503_11_gram7_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276976297a192a172a1a981a821218082a5a28582a1218082a5a285824082a5a28584a1 box17503_11_gram7_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276976297a192a172a1a981a821218082a5a285 box17503_11_gram7_run8_eq (box17503_11_gram7_run16_eq))

def box17503_11_gram7 : Tree 11 := .close 18 0x9276976297a192a172a1a981a821218082a5a28582a1218082a5a285824082a5a28584a1
private theorem box17503_11_gram7_checked : box17503_11_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram7_run (by decide +kernel)

private def box17503_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram6_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_11_gram8_run0 : Option (Grid 11) := box17503_11_gram8_run0Rows.map Grid.ofRows
private theorem box17503_11_gram8_run0_eq : (box17503_11_gram6_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_11_gram8_run0 := by decide +kernel

private theorem box17503_11_gram8_run : box17503_11_gram6_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_11_gram8_run0 :=
  box17503_11_gram8_run0_eq

def box17503_11_gram8 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_11_gram8_checked : box17503_11_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram8_run (by decide +kernel)

def box17503_11_gram6 : Tree 11 := .split 4 0x4210408184a18031 8 10 (-152025850456629) box17503_11_gram7 box17503_11_gram8
private theorem box17503_11_gram6_checked : box17503_11_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram6_run box17503_11_gram6_left_eq box17503_11_gram6_right_eq box17503_11_gram7_checked box17503_11_gram8_checked

def box17503_11_gram4 : Tree 11 := .split 3 0x82a542a1a871 1 8 (54068895662763) box17503_11_gram5 box17503_11_gram6
private theorem box17503_11_gram4_checked : box17503_11_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram4_run box17503_11_gram4_left_eq box17503_11_gram4_right_eq box17503_11_gram5_checked box17503_11_gram6_checked

private theorem box17503_11_gram9_run : box17503_11_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram3_right

private def box17503_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram3_right 0 0 8 10 (-149470853236540) false).map Grid.toRows)
private def box17503_11_gram9_left : Option (Grid 11) := box17503_11_gram9_leftRows.map Grid.ofRows
private theorem box17503_11_gram9_left_eq : splitChild? row17503Orientation.signs box17503_11_gram3_right 0 0 8 10 (-149470853236540) false = box17503_11_gram9_left := by decide +kernel

private def box17503_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram3_right 0 0 8 10 (-149470853236540) true).map Grid.toRows)
private def box17503_11_gram9_right : Option (Grid 11) := box17503_11_gram9_rightRows.map Grid.ofRows
private theorem box17503_11_gram9_right_eq : splitChild? row17503Orientation.signs box17503_11_gram3_right 0 0 8 10 (-149470853236540) true = box17503_11_gram9_right := by decide +kernel

private def box17503_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a985a285))).map Grid.toRows)
private def box17503_11_gram10_run0 : Option (Grid 11) := box17503_11_gram10_run0Rows.map Grid.ofRows
private theorem box17503_11_gram10_run0_eq : (box17503_11_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a985a285)) = box17503_11_gram10_run0 := by decide +kernel

private theorem box17503_11_gram10_run : box17503_11_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a985a285) = box17503_11_gram10_run0 :=
  box17503_11_gram10_run0_eq

private def box17503_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram10_run0 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram10_left : Option (Grid 11) := box17503_11_gram10_leftRows.map Grid.ofRows
private theorem box17503_11_gram10_left_eq : splitChild? row17503Orientation.signs box17503_11_gram10_run0 0 0 1 8 (54068895662763) false = box17503_11_gram10_left := by decide +kernel

private def box17503_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram10_run0 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram10_right : Option (Grid 11) := box17503_11_gram10_rightRows.map Grid.ofRows
private theorem box17503_11_gram10_right_eq : splitChild? row17503Orientation.signs box17503_11_gram10_run0 0 0 1 8 (54068895662763) true = box17503_11_gram10_right := by decide +kernel

private def box17503_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram10_left.bind (run row17503Orientation.signs 8 0xa081a04140818671618384a1708187312180))).map Grid.toRows)
private def box17503_11_gram11_run0 : Option (Grid 11) := box17503_11_gram11_run0Rows.map Grid.ofRows
private theorem box17503_11_gram11_run0_eq : (box17503_11_gram10_left.bind (run row17503Orientation.signs 8 0xa081a04140818671618384a1708187312180)) = box17503_11_gram11_run0 := by decide +kernel

private def box17503_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram11_run0.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_11_gram11_run8 : Option (Grid 11) := box17503_11_gram11_run8Rows.map Grid.ofRows
private theorem box17503_11_gram11_run8_eq : (box17503_11_gram11_run0.bind (run row17503Orientation.signs 1 0xa081)) = box17503_11_gram11_run8 := by decide +kernel

private theorem box17503_11_gram11_run : box17503_11_gram10_left.bind (run row17503Orientation.signs 9 0xa081a04140818671618384a1708187312180) = box17503_11_gram11_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa081a04140818671618384a1708187312180 box17503_11_gram11_run0_eq (box17503_11_gram11_run8_eq)

private def box17503_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram11_run8 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram11_left : Option (Grid 11) := box17503_11_gram11_leftRows.map Grid.ofRows
private theorem box17503_11_gram11_left_eq : splitChild? row17503Orientation.signs box17503_11_gram11_run8 0 0 1 10 (74612961007904) false = box17503_11_gram11_left := by decide +kernel

private def box17503_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram11_run8 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram11_right : Option (Grid 11) := box17503_11_gram11_rightRows.map Grid.ofRows
private theorem box17503_11_gram11_right_eq : splitChild? row17503Orientation.signs box17503_11_gram11_run8 0 0 1 10 (74612961007904) true = box17503_11_gram11_right := by decide +kernel

private def box17503_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram11_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_11_gram12_run0 : Option (Grid 11) := box17503_11_gram12_run0Rows.map Grid.ofRows
private theorem box17503_11_gram12_run0_eq : (box17503_11_gram11_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_11_gram12_run0 := by decide +kernel

private theorem box17503_11_gram12_run : box17503_11_gram11_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_11_gram12_run0 :=
  box17503_11_gram12_run0_eq

def box17503_11_gram12 : Tree 11 := .close 1 0x87a1
private theorem box17503_11_gram12_checked : box17503_11_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram12_run (by decide +kernel)

private def box17503_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram11_right.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281421060844081904142a0918484a1a041))).map Grid.toRows)
private def box17503_11_gram13_run0 : Option (Grid 11) := box17503_11_gram13_run0Rows.map Grid.ofRows
private theorem box17503_11_gram13_run0_eq : (box17503_11_gram11_right.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281421060844081904142a0918484a1a041)) = box17503_11_gram13_run0 := by decide +kernel

private def box17503_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram13_run0.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281))).map Grid.toRows)
private def box17503_11_gram13_run8 : Option (Grid 11) := box17503_11_gram13_run8Rows.map Grid.ofRows
private theorem box17503_11_gram13_run8_eq : (box17503_11_gram13_run0.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281)) = box17503_11_gram13_run8 := by decide +kernel

private def box17503_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram13_run8.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120))).map Grid.toRows)
private def box17503_11_gram13_run16 : Option (Grid 11) := box17503_11_gram13_run16Rows.map Grid.ofRows
private theorem box17503_11_gram13_run16_eq : (box17503_11_gram13_run8.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120)) = box17503_11_gram13_run16 := by decide +kernel

private def box17503_11_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram13_run16.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073))).map Grid.toRows)
private def box17503_11_gram13_run24 : Option (Grid 11) := box17503_11_gram13_run24Rows.map Grid.ofRows
private theorem box17503_11_gram13_run24_eq : (box17503_11_gram13_run16.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073)) = box17503_11_gram13_run24 := by decide +kernel

private def box17503_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram13_run24.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0))).map Grid.toRows)
private def box17503_11_gram13_run32 : Option (Grid 11) := box17503_11_gram13_run32Rows.map Grid.ofRows
private theorem box17503_11_gram13_run32_eq : (box17503_11_gram13_run24.bind (run row17503Orientation.signs 8 0x21766194918491a26482a94292a1867184a0)) = box17503_11_gram13_run32 := by decide +kernel

private def box17503_11_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram13_run32.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_11_gram13_run40 : Option (Grid 11) := box17503_11_gram13_run40Rows.map Grid.ofRows
private theorem box17503_11_gram13_run40_eq : (box17503_11_gram13_run32.bind (run row17503Orientation.signs 1 0x2176)) = box17503_11_gram13_run40 := by decide +kernel

private theorem box17503_11_gram13_run : box17503_11_gram11_right.bind (run row17503Orientation.signs 41 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281421060844081904142a0918484a1a041) = box17503_11_gram13_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281421060844081904142a0918484a1a041 box17503_11_gram13_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281 box17503_11_gram13_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120 box17503_11_gram13_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073 box17503_11_gram13_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x21766194918491a26482a94292a1867184a0 box17503_11_gram13_run32_eq (box17503_11_gram13_run40_eq)))))

def box17503_11_gram13 : Tree 11 := .close 41 0x21766194918491a26482a94292a1867184a0a980428021804296927682a5a285a073906292a182a172a1a321218064206120321021a882a5a28582a14280a2404281421060844081904142a0918484a1a041
private theorem box17503_11_gram13_checked : box17503_11_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram13_run (by decide +kernel)

def box17503_11_gram11 : Tree 11 := .split 9 0xa081a04140818671618384a1708187312180 1 10 (74612961007904) box17503_11_gram12 box17503_11_gram13
private theorem box17503_11_gram11_checked : box17503_11_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram11_run box17503_11_gram11_left_eq box17503_11_gram11_right_eq box17503_11_gram12_checked box17503_11_gram13_checked

private def box17503_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_11_gram14_run0 : Option (Grid 11) := box17503_11_gram14_run0Rows.map Grid.ofRows
private theorem box17503_11_gram14_run0_eq : (box17503_11_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_11_gram14_run0 := by decide +kernel

private theorem box17503_11_gram14_run : box17503_11_gram10_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_11_gram14_run0 :=
  box17503_11_gram14_run0_eq

private def box17503_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram14_run0 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram14_left : Option (Grid 11) := box17503_11_gram14_leftRows.map Grid.ofRows
private theorem box17503_11_gram14_left_eq : splitChild? row17503Orientation.signs box17503_11_gram14_run0 0 0 1 10 (74612961007904) false = box17503_11_gram14_left := by decide +kernel

private def box17503_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram14_run0 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram14_right : Option (Grid 11) := box17503_11_gram14_rightRows.map Grid.ofRows
private theorem box17503_11_gram14_right_eq : splitChild? row17503Orientation.signs box17503_11_gram14_run0 0 0 1 10 (74612961007904) true = box17503_11_gram14_right := by decide +kernel

private def box17503_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram14_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram15_run0 : Option (Grid 11) := box17503_11_gram15_run0Rows.map Grid.ofRows
private theorem box17503_11_gram15_run0_eq : (box17503_11_gram14_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram15_run0 := by decide +kernel

private theorem box17503_11_gram15_run : box17503_11_gram14_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram15_run0 :=
  box17503_11_gram15_run0_eq

private def box17503_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram15_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram15_left : Option (Grid 11) := box17503_11_gram15_leftRows.map Grid.ofRows
private theorem box17503_11_gram15_left_eq : splitChild? row17503Orientation.signs box17503_11_gram15_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram15_left := by decide +kernel

private def box17503_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram15_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram15_right : Option (Grid 11) := box17503_11_gram15_rightRows.map Grid.ofRows
private theorem box17503_11_gram15_right_eq : splitChild? row17503Orientation.signs box17503_11_gram15_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram15_right := by decide +kernel

private def box17503_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram15_left.bind (run row17503Orientation.signs 5 0x97a1a984718387a184a1))).map Grid.toRows)
private def box17503_11_gram16_run0 : Option (Grid 11) := box17503_11_gram16_run0Rows.map Grid.ofRows
private theorem box17503_11_gram16_run0_eq : (box17503_11_gram15_left.bind (run row17503Orientation.signs 5 0x97a1a984718387a184a1)) = box17503_11_gram16_run0 := by decide +kernel

private theorem box17503_11_gram16_run : box17503_11_gram15_left.bind (run row17503Orientation.signs 5 0x97a1a984718387a184a1) = box17503_11_gram16_run0 :=
  box17503_11_gram16_run0_eq

private def box17503_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram16_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram16_left : Option (Grid 11) := box17503_11_gram16_leftRows.map Grid.ofRows
private theorem box17503_11_gram16_left_eq : splitChild? row17503Orientation.signs box17503_11_gram16_run0 0 0 1 8 (78286765506018) false = box17503_11_gram16_left := by decide +kernel

private def box17503_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram16_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram16_right : Option (Grid 11) := box17503_11_gram16_rightRows.map Grid.ofRows
private theorem box17503_11_gram16_right_eq : splitChild? row17503Orientation.signs box17503_11_gram16_run0 0 0 1 8 (78286765506018) true = box17503_11_gram16_right := by decide +kernel

private def box17503_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram16_left.bind (run row17503Orientation.signs 8 0x321021a932a8a387927682a5a28587a182a17281827187312180))).map Grid.toRows)
private def box17503_11_gram17_run0 : Option (Grid 11) := box17503_11_gram17_run0Rows.map Grid.ofRows
private theorem box17503_11_gram17_run0_eq : (box17503_11_gram16_left.bind (run row17503Orientation.signs 8 0x321021a932a8a387927682a5a28587a182a17281827187312180)) = box17503_11_gram17_run0 := by decide +kernel

private def box17503_11_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram17_run0.bind (run row17503Orientation.signs 5 0x321021a932a8a3879276))).map Grid.toRows)
private def box17503_11_gram17_run8 : Option (Grid 11) := box17503_11_gram17_run8Rows.map Grid.ofRows
private theorem box17503_11_gram17_run8_eq : (box17503_11_gram17_run0.bind (run row17503Orientation.signs 5 0x321021a932a8a3879276)) = box17503_11_gram17_run8 := by decide +kernel

private theorem box17503_11_gram17_run : box17503_11_gram16_left.bind (run row17503Orientation.signs 13 0x321021a932a8a387927682a5a28587a182a17281827187312180) = box17503_11_gram17_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x321021a932a8a387927682a5a28587a182a17281827187312180 box17503_11_gram17_run0_eq (box17503_11_gram17_run8_eq)

def box17503_11_gram17 : Tree 11 := .close 13 0x321021a932a8a387927682a5a28587a182a17281827187312180
private theorem box17503_11_gram17_checked : box17503_11_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram17_run (by decide +kernel)

private def box17503_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram16_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a18271a98021809184908484a1a0818031))).map Grid.toRows)
private def box17503_11_gram18_run0 : Option (Grid 11) := box17503_11_gram18_run0Rows.map Grid.ofRows
private theorem box17503_11_gram18_run0_eq : (box17503_11_gram16_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a18271a98021809184908484a1a0818031)) = box17503_11_gram18_run0 := by decide +kernel

private def box17503_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram18_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1))).map Grid.toRows)
private def box17503_11_gram18_run8 : Option (Grid 11) := box17503_11_gram18_run8Rows.map Grid.ofRows
private theorem box17503_11_gram18_run8_eq : (box17503_11_gram18_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1)) = box17503_11_gram18_run8 := by decide +kernel

private theorem box17503_11_gram18_run : box17503_11_gram16_right.bind (run row17503Orientation.signs 16 0x21a72187729682a5a28597a192a182a18271a98021809184908484a1a0818031) = box17503_11_gram18_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a72187729682a5a28597a192a182a18271a98021809184908484a1a0818031 box17503_11_gram18_run0_eq (box17503_11_gram18_run8_eq)

def box17503_11_gram18 : Tree 11 := .close 16 0x21a72187729682a5a28597a192a182a18271a98021809184908484a1a0818031
private theorem box17503_11_gram18_checked : box17503_11_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram18_run (by decide +kernel)

def box17503_11_gram16 : Tree 11 := .split 5 0x97a1a984718387a184a1 1 8 (78286765506018) box17503_11_gram17 box17503_11_gram18
private theorem box17503_11_gram16_checked : box17503_11_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram16_run box17503_11_gram16_left_eq box17503_11_gram16_right_eq box17503_11_gram17_checked box17503_11_gram18_checked

private def box17503_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram15_right.bind (run row17503Orientation.signs 8 0xa280a08782a5a285a08550a282a1a08182718031703171837083817387a1))).map Grid.toRows)
private def box17503_11_gram19_run0 : Option (Grid 11) := box17503_11_gram19_run0Rows.map Grid.ofRows
private theorem box17503_11_gram19_run0_eq : (box17503_11_gram15_right.bind (run row17503Orientation.signs 8 0xa280a08782a5a285a08550a282a1a08182718031703171837083817387a1)) = box17503_11_gram19_run0 := by decide +kernel

private def box17503_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram19_run0.bind (run row17503Orientation.signs 7 0xa280a08782a5a285a08550a282a1))).map Grid.toRows)
private def box17503_11_gram19_run8 : Option (Grid 11) := box17503_11_gram19_run8Rows.map Grid.ofRows
private theorem box17503_11_gram19_run8_eq : (box17503_11_gram19_run0.bind (run row17503Orientation.signs 7 0xa280a08782a5a285a08550a282a1)) = box17503_11_gram19_run8 := by decide +kernel

private theorem box17503_11_gram19_run : box17503_11_gram15_right.bind (run row17503Orientation.signs 15 0xa280a08782a5a285a08550a282a1a08182718031703171837083817387a1) = box17503_11_gram19_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa280a08782a5a285a08550a282a1a08182718031703171837083817387a1 box17503_11_gram19_run0_eq (box17503_11_gram19_run8_eq)

def box17503_11_gram19 : Tree 11 := .close 15 0xa280a08782a5a285a08550a282a1a08182718031703171837083817387a1
private theorem box17503_11_gram19_checked : box17503_11_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram19_run (by decide +kernel)

def box17503_11_gram15 : Tree 11 := .split 1 0xa041 8 10 (-174423483979418) box17503_11_gram16 box17503_11_gram19
private theorem box17503_11_gram15_checked : box17503_11_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram15_run box17503_11_gram15_left_eq box17503_11_gram15_right_eq box17503_11_gram16_checked box17503_11_gram19_checked

private def box17503_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram14_right.bind (run row17503Orientation.signs 4 0x4081a041904184a1))).map Grid.toRows)
private def box17503_11_gram20_run0 : Option (Grid 11) := box17503_11_gram20_run0Rows.map Grid.ofRows
private theorem box17503_11_gram20_run0_eq : (box17503_11_gram14_right.bind (run row17503Orientation.signs 4 0x4081a041904184a1)) = box17503_11_gram20_run0 := by decide +kernel

private theorem box17503_11_gram20_run : box17503_11_gram14_right.bind (run row17503Orientation.signs 4 0x4081a041904184a1) = box17503_11_gram20_run0 :=
  box17503_11_gram20_run0_eq

private def box17503_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram20_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram20_left : Option (Grid 11) := box17503_11_gram20_leftRows.map Grid.ofRows
private theorem box17503_11_gram20_left_eq : splitChild? row17503Orientation.signs box17503_11_gram20_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram20_left := by decide +kernel

private def box17503_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram20_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram20_right : Option (Grid 11) := box17503_11_gram20_rightRows.map Grid.ofRows
private theorem box17503_11_gram20_right_eq : splitChild? row17503Orientation.signs box17503_11_gram20_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram20_right := by decide +kernel

private def box17503_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram20_left.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_11_gram21_run0 : Option (Grid 11) := box17503_11_gram21_run0Rows.map Grid.ofRows
private theorem box17503_11_gram21_run0_eq : (box17503_11_gram20_left.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_11_gram21_run0 := by decide +kernel

private theorem box17503_11_gram21_run : box17503_11_gram20_left.bind (run row17503Orientation.signs 1 0x84a0) = box17503_11_gram21_run0 :=
  box17503_11_gram21_run0_eq

private def box17503_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram21_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram21_left : Option (Grid 11) := box17503_11_gram21_leftRows.map Grid.ofRows
private theorem box17503_11_gram21_left_eq : splitChild? row17503Orientation.signs box17503_11_gram21_run0 0 0 1 8 (78286765506018) false = box17503_11_gram21_left := by decide +kernel

private def box17503_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram21_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram21_right : Option (Grid 11) := box17503_11_gram21_rightRows.map Grid.ofRows
private theorem box17503_11_gram21_right_eq : splitChild? row17503Orientation.signs box17503_11_gram21_run0 0 0 1 8 (78286765506018) true = box17503_11_gram21_right := by decide +kernel

private def box17503_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram21_left.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a0428021804210718387a184a14081873180312180))).map Grid.toRows)
private def box17503_11_gram22_run0 : Option (Grid 11) := box17503_11_gram22_run0Rows.map Grid.ofRows
private theorem box17503_11_gram22_run0_eq : (box17503_11_gram21_left.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a0428021804210718387a184a14081873180312180)) = box17503_11_gram22_run0 := by decide +kernel

private def box17503_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram22_run0.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a042802180))).map Grid.toRows)
private def box17503_11_gram22_run8 : Option (Grid 11) := box17503_11_gram22_run8Rows.map Grid.ofRows
private theorem box17503_11_gram22_run8_eq : (box17503_11_gram22_run0.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a042802180)) = box17503_11_gram22_run8 := by decide +kernel

private def box17503_11_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram22_run8.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4))).map Grid.toRows)
private def box17503_11_gram22_run16 : Option (Grid 11) := box17503_11_gram22_run16Rows.map Grid.ofRows
private theorem box17503_11_gram22_run16_eq : (box17503_11_gram22_run8.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4)) = box17503_11_gram22_run16 := by decide +kernel

private def box17503_11_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram22_run16.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a2817281))).map Grid.toRows)
private def box17503_11_gram22_run24 : Option (Grid 11) := box17503_11_gram22_run24Rows.map Grid.ofRows
private theorem box17503_11_gram22_run24_eq : (box17503_11_gram22_run16.bind (run row17503Orientation.signs 8 0x207660848692607292a182a1a2817281)) = box17503_11_gram22_run24 := by decide +kernel

private theorem box17503_11_gram22_run : box17503_11_gram21_left.bind (run row17503Orientation.signs 32 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a0428021804210718387a184a14081873180312180) = box17503_11_gram22_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a0428021804210718387a184a14081873180312180 box17503_11_gram22_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a042802180 box17503_11_gram22_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4 box17503_11_gram22_run16_eq (box17503_11_gram22_run24_eq)))

def box17503_11_gram22 : Tree 11 := .close 32 0x207660848692607292a182a1a28172817081872121807296927682a5a28592a4a984918482a17281a24184a0428021804210718387a184a14081873180312180
private theorem box17503_11_gram22_checked : box17503_11_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram22_run (by decide +kernel)

private def box17503_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram21_right.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0a9802180918474a17481a08140818031))).map Grid.toRows)
private def box17503_11_gram23_run0 : Option (Grid 11) := box17503_11_gram23_run0Rows.map Grid.ofRows
private theorem box17503_11_gram23_run0_eq : (box17503_11_gram21_right.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0a9802180918474a17481a08140818031)) = box17503_11_gram23_run0 := by decide +kernel

private def box17503_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram23_run0.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0))).map Grid.toRows)
private def box17503_11_gram23_run8 : Option (Grid 11) := box17503_11_gram23_run8Rows.map Grid.ofRows
private theorem box17503_11_gram23_run8_eq : (box17503_11_gram23_run0.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0)) = box17503_11_gram23_run8 := by decide +kernel

private def box17503_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram23_run8.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084))).map Grid.toRows)
private def box17503_11_gram23_run16 : Option (Grid 11) := box17503_11_gram23_run16Rows.map Grid.ofRows
private theorem box17503_11_gram23_run16_eq : (box17503_11_gram23_run8.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084)) = box17503_11_gram23_run16 := by decide +kernel

private def box17503_11_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram23_run16.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5))).map Grid.toRows)
private def box17503_11_gram23_run24 : Option (Grid 11) := box17503_11_gram23_run24Rows.map Grid.ofRows
private theorem box17503_11_gram23_run24_eq : (box17503_11_gram23_run16.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5)) = box17503_11_gram23_run24 := by decide +kernel

private def box17503_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram23_run24.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a97296))).map Grid.toRows)
private def box17503_11_gram23_run32 : Option (Grid 11) := box17503_11_gram23_run32Rows.map Grid.ofRows
private theorem box17503_11_gram23_run32_eq : (box17503_11_gram23_run24.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a97296)) = box17503_11_gram23_run32 := by decide +kernel

private def box17503_11_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram23_run32.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a2))).map Grid.toRows)
private def box17503_11_gram23_run40 : Option (Grid 11) := box17503_11_gram23_run40Rows.map Grid.ofRows
private theorem box17503_11_gram23_run40_eq : (box17503_11_gram23_run32.bind (run row17503Orientation.signs 8 0x9862864292a1a9804280218082408420427682a5a28591a2)) = box17503_11_gram23_run40 := by decide +kernel

private def box17503_11_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram23_run40.bind (run row17503Orientation.signs 4 0x9862864292a1a980))).map Grid.toRows)
private def box17503_11_gram23_run48 : Option (Grid 11) := box17503_11_gram23_run48Rows.map Grid.ofRows
private theorem box17503_11_gram23_run48_eq : (box17503_11_gram23_run40.bind (run row17503Orientation.signs 4 0x9862864292a1a980)) = box17503_11_gram23_run48 := by decide +kernel

private theorem box17503_11_gram23_run : box17503_11_gram21_right.bind (run row17503Orientation.signs 52 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0a9802180918474a17481a08140818031) = box17503_11_gram23_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0a9802180918474a17481a08140818031 box17503_11_gram23_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0 box17503_11_gram23_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084 box17503_11_gram23_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5 box17503_11_gram23_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a97296 box17503_11_gram23_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x9862864292a1a9804280218082408420427682a5a28591a2 box17503_11_gram23_run40_eq (box17503_11_gram23_run48_eq))))))

def box17503_11_gram23 : Tree 11 := .close 52 0x9862864292a1a9804280218082408420427682a5a28591a290a2869292a172a182a0218064a9729682a5a28591a292a182a1a980218082a5a28582549081428082a5a28591849084825484a04280421090a1a041904184a0a9802180918474a17481a08140818031
private theorem box17503_11_gram23_checked : box17503_11_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram23_run (by decide +kernel)

def box17503_11_gram21 : Tree 11 := .split 1 0x84a0 1 8 (78286765506018) box17503_11_gram22 box17503_11_gram23
private theorem box17503_11_gram21_checked : box17503_11_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram21_run box17503_11_gram21_left_eq box17503_11_gram21_right_eq box17503_11_gram22_checked box17503_11_gram23_checked

private theorem box17503_11_gram24_run : box17503_11_gram20_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram20_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram20_right

private def box17503_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram20_right 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram24_left : Option (Grid 11) := box17503_11_gram24_leftRows.map Grid.ofRows
private theorem box17503_11_gram24_left_eq : splitChild? row17503Orientation.signs box17503_11_gram20_right 0 0 1 8 (78286765506018) false = box17503_11_gram24_left := by decide +kernel

private def box17503_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram20_right 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram24_right : Option (Grid 11) := box17503_11_gram24_rightRows.map Grid.ofRows
private theorem box17503_11_gram24_right_eq : splitChild? row17503Orientation.signs box17503_11_gram20_right 0 0 1 8 (78286765506018) true = box17503_11_gram24_right := by decide +kernel

private def box17503_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram24_left.bind (run row17503Orientation.signs 7 0x812021a882a5a28582a180312180))).map Grid.toRows)
private def box17503_11_gram25_run0 : Option (Grid 11) := box17503_11_gram25_run0Rows.map Grid.ofRows
private theorem box17503_11_gram25_run0_eq : (box17503_11_gram24_left.bind (run row17503Orientation.signs 7 0x812021a882a5a28582a180312180)) = box17503_11_gram25_run0 := by decide +kernel

private theorem box17503_11_gram25_run : box17503_11_gram24_left.bind (run row17503Orientation.signs 7 0x812021a882a5a28582a180312180) = box17503_11_gram25_run0 :=
  box17503_11_gram25_run0_eq

def box17503_11_gram25 : Tree 11 := .close 7 0x812021a882a5a28582a180312180
private theorem box17503_11_gram25_checked : box17503_11_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram25_run (by decide +kernel)

private def box17503_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram24_right.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1a24182314280421032102180a0818031))).map Grid.toRows)
private def box17503_11_gram26_run0 : Option (Grid 11) := box17503_11_gram26_run0Rows.map Grid.ofRows
private theorem box17503_11_gram26_run0_eq : (box17503_11_gram24_right.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1a24182314280421032102180a0818031)) = box17503_11_gram26_run0 := by decide +kernel

private def box17503_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram26_run0.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1))).map Grid.toRows)
private def box17503_11_gram26_run8 : Option (Grid 11) := box17503_11_gram26_run8Rows.map Grid.ofRows
private theorem box17503_11_gram26_run8_eq : (box17503_11_gram26_run0.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1)) = box17503_11_gram26_run8 := by decide +kernel

private def box17503_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram26_run8.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a082))).map Grid.toRows)
private def box17503_11_gram26_run16 : Option (Grid 11) := box17503_11_gram26_run16Rows.map Grid.ofRows
private theorem box17503_11_gram26_run16_eq : (box17503_11_gram26_run8.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a082)) = box17503_11_gram26_run16 := by decide +kernel

private def box17503_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram26_run16.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0))).map Grid.toRows)
private def box17503_11_gram26_run24 : Option (Grid 11) := box17503_11_gram26_run24Rows.map Grid.ofRows
private theorem box17503_11_gram26_run24_eq : (box17503_11_gram26_run16.bind (run row17503Orientation.signs 8 0x64926482645292a142a1428184a082a021a0)) = box17503_11_gram26_run24 := by decide +kernel

private def box17503_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram26_run24.bind (run row17503Orientation.signs 1 0x6492))).map Grid.toRows)
private def box17503_11_gram26_run32 : Option (Grid 11) := box17503_11_gram26_run32Rows.map Grid.ofRows
private theorem box17503_11_gram26_run32_eq : (box17503_11_gram26_run24.bind (run row17503Orientation.signs 1 0x6492)) = box17503_11_gram26_run32 := by decide +kernel

private theorem box17503_11_gram26_run : box17503_11_gram24_right.bind (run row17503Orientation.signs 33 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1a24182314280421032102180a0818031) = box17503_11_gram26_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1a24182314280421032102180a0818031 box17503_11_gram26_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1 box17503_11_gram26_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a082 box17503_11_gram26_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x64926482645292a142a1428184a082a021a0 box17503_11_gram26_run24_eq (box17503_11_gram26_run32_eq))))

def box17503_11_gram26 : Tree 11 := .close 33 0x64926482645292a142a1428184a082a021a0a980927682a5a28554a286926582a08272a1928182a0218082a5a28592a482a1a24182314280421032102180a0818031
private theorem box17503_11_gram26_checked : box17503_11_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram26_run (by decide +kernel)

def box17503_11_gram24 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram25 box17503_11_gram26
private theorem box17503_11_gram24_checked : box17503_11_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram24_run box17503_11_gram24_left_eq box17503_11_gram24_right_eq box17503_11_gram25_checked box17503_11_gram26_checked

def box17503_11_gram20 : Tree 11 := .split 4 0x4081a041904184a1 8 10 (-174423483979418) box17503_11_gram21 box17503_11_gram24
private theorem box17503_11_gram20_checked : box17503_11_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram20_run box17503_11_gram20_left_eq box17503_11_gram20_right_eq box17503_11_gram21_checked box17503_11_gram24_checked

def box17503_11_gram14 : Tree 11 := .split 3 0x408184a18031 1 10 (74612961007904) box17503_11_gram15 box17503_11_gram20
private theorem box17503_11_gram14_checked : box17503_11_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram14_run box17503_11_gram14_left_eq box17503_11_gram14_right_eq box17503_11_gram15_checked box17503_11_gram20_checked

def box17503_11_gram10 : Tree 11 := .split 7 0x82a5a28582a5a28582a5a985a285 1 8 (54068895662763) box17503_11_gram11 box17503_11_gram14
private theorem box17503_11_gram10_checked : box17503_11_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram10_run box17503_11_gram10_left_eq box17503_11_gram10_right_eq box17503_11_gram11_checked box17503_11_gram14_checked

private theorem box17503_11_gram27_run : box17503_11_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram9_right

private def box17503_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram9_right 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram27_left : Option (Grid 11) := box17503_11_gram27_leftRows.map Grid.ofRows
private theorem box17503_11_gram27_left_eq : splitChild? row17503Orientation.signs box17503_11_gram9_right 0 0 1 8 (54068895662763) false = box17503_11_gram27_left := by decide +kernel

private def box17503_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram9_right 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram27_right : Option (Grid 11) := box17503_11_gram27_rightRows.map Grid.ofRows
private theorem box17503_11_gram27_right_eq : splitChild? row17503Orientation.signs box17503_11_gram9_right 0 0 1 8 (54068895662763) true = box17503_11_gram27_right := by decide +kernel

private def box17503_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram27_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_11_gram28_run0 : Option (Grid 11) := box17503_11_gram28_run0Rows.map Grid.ofRows
private theorem box17503_11_gram28_run0_eq : (box17503_11_gram27_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_11_gram28_run0 := by decide +kernel

private theorem box17503_11_gram28_run : box17503_11_gram27_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_11_gram28_run0 :=
  box17503_11_gram28_run0_eq

def box17503_11_gram28 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_11_gram28_checked : box17503_11_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram28_run (by decide +kernel)

private def box17503_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram27_right.bind (run row17503Orientation.signs 5 0xa081a041408184a18031))).map Grid.toRows)
private def box17503_11_gram29_run0 : Option (Grid 11) := box17503_11_gram29_run0Rows.map Grid.ofRows
private theorem box17503_11_gram29_run0_eq : (box17503_11_gram27_right.bind (run row17503Orientation.signs 5 0xa081a041408184a18031)) = box17503_11_gram29_run0 := by decide +kernel

private theorem box17503_11_gram29_run : box17503_11_gram27_right.bind (run row17503Orientation.signs 5 0xa081a041408184a18031) = box17503_11_gram29_run0 :=
  box17503_11_gram29_run0_eq

private def box17503_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram29_run0 0 0 1 10 (74612961007904) false).map Grid.toRows)
private def box17503_11_gram29_left : Option (Grid 11) := box17503_11_gram29_leftRows.map Grid.ofRows
private theorem box17503_11_gram29_left_eq : splitChild? row17503Orientation.signs box17503_11_gram29_run0 0 0 1 10 (74612961007904) false = box17503_11_gram29_left := by decide +kernel

private def box17503_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram29_run0 0 0 1 10 (74612961007904) true).map Grid.toRows)
private def box17503_11_gram29_right : Option (Grid 11) := box17503_11_gram29_rightRows.map Grid.ofRows
private theorem box17503_11_gram29_right_eq : splitChild? row17503Orientation.signs box17503_11_gram29_run0 0 0 1 10 (74612961007904) true = box17503_11_gram29_right := by decide +kernel

private theorem box17503_11_gram30_run : box17503_11_gram29_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram29_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram29_left

private def box17503_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram29_left 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram30_left : Option (Grid 11) := box17503_11_gram30_leftRows.map Grid.ofRows
private theorem box17503_11_gram30_left_eq : splitChild? row17503Orientation.signs box17503_11_gram29_left 0 0 8 10 (-124518222493662) false = box17503_11_gram30_left := by decide +kernel

private def box17503_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram29_left 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram30_right : Option (Grid 11) := box17503_11_gram30_rightRows.map Grid.ofRows
private theorem box17503_11_gram30_right_eq : splitChild? row17503Orientation.signs box17503_11_gram29_left 0 0 8 10 (-124518222493662) true = box17503_11_gram30_right := by decide +kernel

private def box17503_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram30_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_11_gram31_run0 : Option (Grid 11) := box17503_11_gram31_run0Rows.map Grid.ofRows
private theorem box17503_11_gram31_run0_eq : (box17503_11_gram30_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_11_gram31_run0 := by decide +kernel

private theorem box17503_11_gram31_run : box17503_11_gram30_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_11_gram31_run0 :=
  box17503_11_gram31_run0_eq

def box17503_11_gram31 : Tree 11 := .close 2 0x817387a1
private theorem box17503_11_gram31_checked : box17503_11_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram31_run (by decide +kernel)

private def box17503_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram30_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_11_gram32_run0 : Option (Grid 11) := box17503_11_gram32_run0Rows.map Grid.ofRows
private theorem box17503_11_gram32_run0_eq : (box17503_11_gram30_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_11_gram32_run0 := by decide +kernel

private theorem box17503_11_gram32_run : box17503_11_gram30_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_11_gram32_run0 :=
  box17503_11_gram32_run0_eq

def box17503_11_gram32 : Tree 11 := .close 1 0x87a1
private theorem box17503_11_gram32_checked : box17503_11_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram32_run (by decide +kernel)

def box17503_11_gram30 : Tree 11 := .split 0 0x0 8 10 (-124518222493662) box17503_11_gram31 box17503_11_gram32
private theorem box17503_11_gram30_checked : box17503_11_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram30_run box17503_11_gram30_left_eq box17503_11_gram30_right_eq box17503_11_gram31_checked box17503_11_gram32_checked

private def box17503_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram29_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram33_run0 : Option (Grid 11) := box17503_11_gram33_run0Rows.map Grid.ofRows
private theorem box17503_11_gram33_run0_eq : (box17503_11_gram29_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram33_run0 := by decide +kernel

private theorem box17503_11_gram33_run : box17503_11_gram29_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram33_run0 :=
  box17503_11_gram33_run0_eq

private def box17503_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram33_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram33_left : Option (Grid 11) := box17503_11_gram33_leftRows.map Grid.ofRows
private theorem box17503_11_gram33_left_eq : splitChild? row17503Orientation.signs box17503_11_gram33_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram33_left := by decide +kernel

private def box17503_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram33_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram33_right : Option (Grid 11) := box17503_11_gram33_rightRows.map Grid.ofRows
private theorem box17503_11_gram33_right_eq : splitChild? row17503Orientation.signs box17503_11_gram33_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram33_right := by decide +kernel

private def box17503_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram33_left.bind (run row17503Orientation.signs 3 0x70a882a5a285))).map Grid.toRows)
private def box17503_11_gram34_run0 : Option (Grid 11) := box17503_11_gram34_run0Rows.map Grid.ofRows
private theorem box17503_11_gram34_run0_eq : (box17503_11_gram33_left.bind (run row17503Orientation.signs 3 0x70a882a5a285)) = box17503_11_gram34_run0 := by decide +kernel

private theorem box17503_11_gram34_run : box17503_11_gram33_left.bind (run row17503Orientation.signs 3 0x70a882a5a285) = box17503_11_gram34_run0 :=
  box17503_11_gram34_run0_eq

private def box17503_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram34_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram34_left : Option (Grid 11) := box17503_11_gram34_leftRows.map Grid.ofRows
private theorem box17503_11_gram34_left_eq : splitChild? row17503Orientation.signs box17503_11_gram34_run0 0 0 1 8 (78286765506018) false = box17503_11_gram34_left := by decide +kernel

private def box17503_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram34_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram34_right : Option (Grid 11) := box17503_11_gram34_rightRows.map Grid.ofRows
private theorem box17503_11_gram34_right_eq : splitChild? row17503Orientation.signs box17503_11_gram34_run0 0 0 1 8 (78286765506018) true = box17503_11_gram34_right := by decide +kernel

private def box17503_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram34_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_11_gram35_run0 : Option (Grid 11) := box17503_11_gram35_run0Rows.map Grid.ofRows
private theorem box17503_11_gram35_run0_eq : (box17503_11_gram34_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_11_gram35_run0 := by decide +kernel

private theorem box17503_11_gram35_run : box17503_11_gram34_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_11_gram35_run0 :=
  box17503_11_gram35_run0_eq

def box17503_11_gram35 : Tree 11 := .close 2 0x87a18731
private theorem box17503_11_gram35_checked : box17503_11_gram35.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram35_run (by decide +kernel)

private def box17503_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram34_right.bind (run row17503Orientation.signs 8 0x84a04081904184a0518053a850a8a07350a284a1a381a08140818031))).map Grid.toRows)
private def box17503_11_gram36_run0 : Option (Grid 11) := box17503_11_gram36_run0Rows.map Grid.ofRows
private theorem box17503_11_gram36_run0_eq : (box17503_11_gram34_right.bind (run row17503Orientation.signs 8 0x84a04081904184a0518053a850a8a07350a284a1a381a08140818031)) = box17503_11_gram36_run0 := by decide +kernel

private def box17503_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram36_run0.bind (run row17503Orientation.signs 6 0x84a04081904184a0518053a8))).map Grid.toRows)
private def box17503_11_gram36_run8 : Option (Grid 11) := box17503_11_gram36_run8Rows.map Grid.ofRows
private theorem box17503_11_gram36_run8_eq : (box17503_11_gram36_run0.bind (run row17503Orientation.signs 6 0x84a04081904184a0518053a8)) = box17503_11_gram36_run8 := by decide +kernel

private theorem box17503_11_gram36_run : box17503_11_gram34_right.bind (run row17503Orientation.signs 14 0x84a04081904184a0518053a850a8a07350a284a1a381a08140818031) = box17503_11_gram36_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84a04081904184a0518053a850a8a07350a284a1a381a08140818031 box17503_11_gram36_run0_eq (box17503_11_gram36_run8_eq)

private def box17503_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram36_run8 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram36_left : Option (Grid 11) := box17503_11_gram36_leftRows.map Grid.ofRows
private theorem box17503_11_gram36_left_eq : splitChild? row17503Orientation.signs box17503_11_gram36_run8 0 0 1 10 (87089276379343) false = box17503_11_gram36_left := by decide +kernel

private def box17503_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram36_run8 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram36_right : Option (Grid 11) := box17503_11_gram36_rightRows.map Grid.ofRows
private theorem box17503_11_gram36_right_eq : splitChild? row17503Orientation.signs box17503_11_gram36_run8 0 0 1 10 (87089276379343) true = box17503_11_gram36_right := by decide +kernel

private def box17503_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram36_left.bind (run row17503Orientation.signs 8 0x52808250821021a850a8a087a285708350a287a182a1a081))).map Grid.toRows)
private def box17503_11_gram37_run0 : Option (Grid 11) := box17503_11_gram37_run0Rows.map Grid.ofRows
private theorem box17503_11_gram37_run0_eq : (box17503_11_gram36_left.bind (run row17503Orientation.signs 8 0x52808250821021a850a8a087a285708350a287a182a1a081)) = box17503_11_gram37_run0 := by decide +kernel

private def box17503_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram37_run0.bind (run row17503Orientation.signs 4 0x52808250821021a8))).map Grid.toRows)
private def box17503_11_gram37_run8 : Option (Grid 11) := box17503_11_gram37_run8Rows.map Grid.ofRows
private theorem box17503_11_gram37_run8_eq : (box17503_11_gram37_run0.bind (run row17503Orientation.signs 4 0x52808250821021a8)) = box17503_11_gram37_run8 := by decide +kernel

private theorem box17503_11_gram37_run : box17503_11_gram36_left.bind (run row17503Orientation.signs 12 0x52808250821021a850a8a087a285708350a287a182a1a081) = box17503_11_gram37_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x52808250821021a850a8a087a285708350a287a182a1a081 box17503_11_gram37_run0_eq (box17503_11_gram37_run8_eq)

def box17503_11_gram37 : Tree 11 := .close 12 0x52808250821021a850a8a087a285708350a287a182a1a081
private theorem box17503_11_gram37_checked : box17503_11_gram37.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram37_run (by decide +kernel)

private def box17503_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram36_right.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187a0879184908475837183708387a184a1))).map Grid.toRows)
private def box17503_11_gram38_run0 : Option (Grid 11) := box17503_11_gram38_run0Rows.map Grid.ofRows
private theorem box17503_11_gram38_run0_eq : (box17503_11_gram36_right.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187a0879184908475837183708387a184a1)) = box17503_11_gram38_run0 := by decide +kernel

private def box17503_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram38_run0.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187))).map Grid.toRows)
private def box17503_11_gram38_run8 : Option (Grid 11) := box17503_11_gram38_run8Rows.map Grid.ofRows
private theorem box17503_11_gram38_run8_eq : (box17503_11_gram38_run0.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187)) = box17503_11_gram38_run8 := by decide +kernel

private def box17503_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram38_run8.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a19781408182719041))).map Grid.toRows)
private def box17503_11_gram38_run16 : Option (Grid 11) := box17503_11_gram38_run16Rows.map Grid.ofRows
private theorem box17503_11_gram38_run16_eq : (box17503_11_gram38_run8.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a19781408182719041)) = box17503_11_gram38_run16 := by decide +kernel

private def box17503_11_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram38_run16.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a285728591849084))).map Grid.toRows)
private def box17503_11_gram38_run24 : Option (Grid 11) := box17503_11_gram38_run24Rows.map Grid.ofRows
private theorem box17503_11_gram38_run24_eq : (box17503_11_gram38_run16.bind (run row17503Orientation.signs 8 0xa291a281a921a980218021308210321021a9a08792769076a285728591849084)) = box17503_11_gram38_run24 := by decide +kernel

private def box17503_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram38_run24.bind (run row17503Orientation.signs 8 0xa291a281a921a9802180213082103210))).map Grid.toRows)
private def box17503_11_gram38_run32 : Option (Grid 11) := box17503_11_gram38_run32Rows.map Grid.ofRows
private theorem box17503_11_gram38_run32_eq : (box17503_11_gram38_run24.bind (run row17503Orientation.signs 8 0xa291a281a921a9802180213082103210)) = box17503_11_gram38_run32 := by decide +kernel

private theorem box17503_11_gram38_run : box17503_11_gram36_right.bind (run row17503Orientation.signs 40 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187a0879184908475837183708387a184a1) = box17503_11_gram38_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187a0879184908475837183708387a184a1 box17503_11_gram38_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187 box17503_11_gram38_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a19781408182719041 box17503_11_gram38_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a281a921a980218021308210321021a9a08792769076a285728591849084 box17503_11_gram38_run24_eq (box17503_11_gram38_run32_eq))))

def box17503_11_gram38 : Tree 11 := .close 40 0xa291a281a921a980218021308210321021a9a08792769076a2857285918490846073605275a182a197814081827190418731703184a0a980a25051a850a85187a0879184908475837183708387a184a1
private theorem box17503_11_gram38_checked : box17503_11_gram38.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram38_run (by decide +kernel)

def box17503_11_gram36 : Tree 11 := .split 14 0x84a04081904184a0518053a850a8a07350a284a1a381a08140818031 1 10 (87089276379343) box17503_11_gram37 box17503_11_gram38
private theorem box17503_11_gram36_checked : box17503_11_gram36.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram36_run box17503_11_gram36_left_eq box17503_11_gram36_right_eq box17503_11_gram37_checked box17503_11_gram38_checked

def box17503_11_gram34 : Tree 11 := .split 3 0x70a882a5a285 1 8 (78286765506018) box17503_11_gram35 box17503_11_gram36
private theorem box17503_11_gram34_checked : box17503_11_gram34.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram34_run box17503_11_gram34_left_eq box17503_11_gram34_right_eq box17503_11_gram35_checked box17503_11_gram36_checked

private theorem box17503_11_gram39_run : box17503_11_gram33_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram33_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram33_right

private def box17503_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram33_right 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram39_left : Option (Grid 11) := box17503_11_gram39_leftRows.map Grid.ofRows
private theorem box17503_11_gram39_left_eq : splitChild? row17503Orientation.signs box17503_11_gram33_right 0 0 1 8 (78286765506018) false = box17503_11_gram39_left := by decide +kernel

private def box17503_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram33_right 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram39_right : Option (Grid 11) := box17503_11_gram39_rightRows.map Grid.ofRows
private theorem box17503_11_gram39_right_eq : splitChild? row17503Orientation.signs box17503_11_gram33_right 0 0 1 8 (78286765506018) true = box17503_11_gram39_right := by decide +kernel

private def box17503_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram39_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram40_run0 : Option (Grid 11) := box17503_11_gram40_run0Rows.map Grid.ofRows
private theorem box17503_11_gram40_run0_eq : (box17503_11_gram39_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram40_run0 := by decide +kernel

private theorem box17503_11_gram40_run : box17503_11_gram39_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram40_run0 :=
  box17503_11_gram40_run0_eq

def box17503_11_gram40 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram40_checked : box17503_11_gram40.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram40_run (by decide +kernel)

private def box17503_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram39_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_11_gram41_run0 : Option (Grid 11) := box17503_11_gram41_run0Rows.map Grid.ofRows
private theorem box17503_11_gram41_run0_eq : (box17503_11_gram39_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_11_gram41_run0 := by decide +kernel

private theorem box17503_11_gram41_run : box17503_11_gram39_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_11_gram41_run0 :=
  box17503_11_gram41_run0_eq

def box17503_11_gram41 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_11_gram41_checked : box17503_11_gram41.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram41_run (by decide +kernel)

def box17503_11_gram39 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram40 box17503_11_gram41
private theorem box17503_11_gram39_checked : box17503_11_gram39.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram39_run box17503_11_gram39_left_eq box17503_11_gram39_right_eq box17503_11_gram40_checked box17503_11_gram41_checked

def box17503_11_gram33 : Tree 11 := .split 1 0xa041 8 10 (-124518222493662) box17503_11_gram34 box17503_11_gram39
private theorem box17503_11_gram33_checked : box17503_11_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram33_run box17503_11_gram33_left_eq box17503_11_gram33_right_eq box17503_11_gram34_checked box17503_11_gram39_checked

def box17503_11_gram29 : Tree 11 := .split 5 0xa081a041408184a18031 1 10 (74612961007904) box17503_11_gram30 box17503_11_gram33
private theorem box17503_11_gram29_checked : box17503_11_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram29_run box17503_11_gram29_left_eq box17503_11_gram29_right_eq box17503_11_gram30_checked box17503_11_gram33_checked

def box17503_11_gram27 : Tree 11 := .split 0 0x0 1 8 (54068895662763) box17503_11_gram28 box17503_11_gram29
private theorem box17503_11_gram27_checked : box17503_11_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram27_run box17503_11_gram27_left_eq box17503_11_gram27_right_eq box17503_11_gram28_checked box17503_11_gram29_checked

def box17503_11_gram9 : Tree 11 := .split 0 0x0 8 10 (-149470853236540) box17503_11_gram10 box17503_11_gram27
private theorem box17503_11_gram9_checked : box17503_11_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram9_run box17503_11_gram9_left_eq box17503_11_gram9_right_eq box17503_11_gram10_checked box17503_11_gram27_checked

def box17503_11_gram3 : Tree 11 := .split 1 0x8731 1 10 (49660330265026) box17503_11_gram4 box17503_11_gram9
theorem box17503_11_gram3_checked : box17503_11_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram3_run box17503_11_gram3_left_eq box17503_11_gram3_right_eq box17503_11_gram4_checked box17503_11_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
