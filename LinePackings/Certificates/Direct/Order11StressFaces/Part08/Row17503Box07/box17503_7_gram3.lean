module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_7_gram3_run0 : Option (Grid 11) := box17503_7_gram3_run0Rows.map Grid.ofRows
private theorem box17503_7_gram3_run0_eq : (box17503_7_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_7_gram3_run0 := by decide +kernel

private theorem box17503_7_gram3_run : box17503_7_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_7_gram3_run0 :=
  box17503_7_gram3_run0_eq

private def box17503_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram3_run0 0 0 1 10 (45600282120599) false).map Grid.toRows)
private def box17503_7_gram3_left : Option (Grid 11) := box17503_7_gram3_leftRows.map Grid.ofRows
private theorem box17503_7_gram3_left_eq : splitChild? row17503Orientation.signs box17503_7_gram3_run0 0 0 1 10 (45600282120599) false = box17503_7_gram3_left := by decide +kernel

private def box17503_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram3_run0 0 0 1 10 (45600282120599) true).map Grid.toRows)
private def box17503_7_gram3_right : Option (Grid 11) := box17503_7_gram3_rightRows.map Grid.ofRows
private theorem box17503_7_gram3_right_eq : splitChild? row17503Orientation.signs box17503_7_gram3_run0 0 0 1 10 (45600282120599) true = box17503_7_gram3_right := by decide +kernel

private def box17503_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram3_left.bind (run row17503Orientation.signs 6 0xa041408182a584a142a1a871))).map Grid.toRows)
private def box17503_7_gram4_run0 : Option (Grid 11) := box17503_7_gram4_run0Rows.map Grid.ofRows
private theorem box17503_7_gram4_run0_eq : (box17503_7_gram3_left.bind (run row17503Orientation.signs 6 0xa041408182a584a142a1a871)) = box17503_7_gram4_run0 := by decide +kernel

private theorem box17503_7_gram4_run : box17503_7_gram3_left.bind (run row17503Orientation.signs 6 0xa041408182a584a142a1a871) = box17503_7_gram4_run0 :=
  box17503_7_gram4_run0_eq

private def box17503_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram4_run0 0 0 1 8 (51798933726709) false).map Grid.toRows)
private def box17503_7_gram4_left : Option (Grid 11) := box17503_7_gram4_leftRows.map Grid.ofRows
private theorem box17503_7_gram4_left_eq : splitChild? row17503Orientation.signs box17503_7_gram4_run0 0 0 1 8 (51798933726709) false = box17503_7_gram4_left := by decide +kernel

private def box17503_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram4_run0 0 0 1 8 (51798933726709) true).map Grid.toRows)
private def box17503_7_gram4_right : Option (Grid 11) := box17503_7_gram4_rightRows.map Grid.ofRows
private theorem box17503_7_gram4_right_eq : splitChild? row17503Orientation.signs box17503_7_gram4_run0 0 0 1 8 (51798933726709) true = box17503_7_gram4_right := by decide +kernel

private def box17503_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_7_gram5_run0 : Option (Grid 11) := box17503_7_gram5_run0Rows.map Grid.ofRows
private theorem box17503_7_gram5_run0_eq : (box17503_7_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_7_gram5_run0 := by decide +kernel

private theorem box17503_7_gram5_run : box17503_7_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_7_gram5_run0 :=
  box17503_7_gram5_run0_eq

def box17503_7_gram5 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_7_gram5_checked : box17503_7_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram5_run (by decide +kernel)

private def box17503_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram4_right.bind (run row17503Orientation.signs 5 0x421050a2a08140818031))).map Grid.toRows)
private def box17503_7_gram6_run0 : Option (Grid 11) := box17503_7_gram6_run0Rows.map Grid.ofRows
private theorem box17503_7_gram6_run0_eq : (box17503_7_gram4_right.bind (run row17503Orientation.signs 5 0x421050a2a08140818031)) = box17503_7_gram6_run0 := by decide +kernel

private theorem box17503_7_gram6_run : box17503_7_gram4_right.bind (run row17503Orientation.signs 5 0x421050a2a08140818031) = box17503_7_gram6_run0 :=
  box17503_7_gram6_run0_eq

private def box17503_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram6_run0 0 0 8 10 (-154335403759985) false).map Grid.toRows)
private def box17503_7_gram6_left : Option (Grid 11) := box17503_7_gram6_leftRows.map Grid.ofRows
private theorem box17503_7_gram6_left_eq : splitChild? row17503Orientation.signs box17503_7_gram6_run0 0 0 8 10 (-154335403759985) false = box17503_7_gram6_left := by decide +kernel

private def box17503_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram6_run0 0 0 8 10 (-154335403759985) true).map Grid.toRows)
private def box17503_7_gram6_right : Option (Grid 11) := box17503_7_gram6_rightRows.map Grid.ofRows
private theorem box17503_7_gram6_right_eq : splitChild? row17503Orientation.signs box17503_7_gram6_run0 0 0 8 10 (-154335403759985) true = box17503_7_gram6_right := by decide +kernel

private def box17503_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram6_left.bind (run row17503Orientation.signs 8 0x8075508282a1a281827180312180824075a882a5a285817387a184a1))).map Grid.toRows)
private def box17503_7_gram7_run0 : Option (Grid 11) := box17503_7_gram7_run0Rows.map Grid.ofRows
private theorem box17503_7_gram7_run0_eq : (box17503_7_gram6_left.bind (run row17503Orientation.signs 8 0x8075508282a1a281827180312180824075a882a5a285817387a184a1)) = box17503_7_gram7_run0 := by decide +kernel

private def box17503_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram7_run0.bind (run row17503Orientation.signs 6 0x8075508282a1a28182718031))).map Grid.toRows)
private def box17503_7_gram7_run8 : Option (Grid 11) := box17503_7_gram7_run8Rows.map Grid.ofRows
private theorem box17503_7_gram7_run8_eq : (box17503_7_gram7_run0.bind (run row17503Orientation.signs 6 0x8075508282a1a28182718031)) = box17503_7_gram7_run8 := by decide +kernel

private theorem box17503_7_gram7_run : box17503_7_gram6_left.bind (run row17503Orientation.signs 14 0x8075508282a1a281827180312180824075a882a5a285817387a184a1) = box17503_7_gram7_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8075508282a1a281827180312180824075a882a5a285817387a184a1 box17503_7_gram7_run0_eq (box17503_7_gram7_run8_eq)

def box17503_7_gram7 : Tree 11 := .close 14 0x8075508282a1a281827180312180824075a882a5a285817387a184a1
private theorem box17503_7_gram7_checked : box17503_7_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram7_run (by decide +kernel)

private def box17503_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram6_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_7_gram8_run0 : Option (Grid 11) := box17503_7_gram8_run0Rows.map Grid.ofRows
private theorem box17503_7_gram8_run0_eq : (box17503_7_gram6_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_7_gram8_run0 := by decide +kernel

private theorem box17503_7_gram8_run : box17503_7_gram6_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_7_gram8_run0 :=
  box17503_7_gram8_run0_eq

def box17503_7_gram8 : Tree 11 := .close 1 0x87a1
private theorem box17503_7_gram8_checked : box17503_7_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram8_run (by decide +kernel)

def box17503_7_gram6 : Tree 11 := .split 5 0x421050a2a08140818031 8 10 (-154335403759985) box17503_7_gram7 box17503_7_gram8
private theorem box17503_7_gram6_checked : box17503_7_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram6_run box17503_7_gram6_left_eq box17503_7_gram6_right_eq box17503_7_gram7_checked box17503_7_gram8_checked

def box17503_7_gram4 : Tree 11 := .split 6 0xa041408182a584a142a1a871 1 8 (51798933726709) box17503_7_gram5 box17503_7_gram6
private theorem box17503_7_gram4_checked : box17503_7_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram4_run box17503_7_gram4_left_eq box17503_7_gram4_right_eq box17503_7_gram5_checked box17503_7_gram6_checked

private theorem box17503_7_gram9_run : box17503_7_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram3_right

private def box17503_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram3_right 0 0 8 10 (-146971197012410) false).map Grid.toRows)
private def box17503_7_gram9_left : Option (Grid 11) := box17503_7_gram9_leftRows.map Grid.ofRows
private theorem box17503_7_gram9_left_eq : splitChild? row17503Orientation.signs box17503_7_gram3_right 0 0 8 10 (-146971197012410) false = box17503_7_gram9_left := by decide +kernel

private def box17503_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram3_right 0 0 8 10 (-146971197012410) true).map Grid.toRows)
private def box17503_7_gram9_right : Option (Grid 11) := box17503_7_gram9_rightRows.map Grid.ofRows
private theorem box17503_7_gram9_right_eq : splitChild? row17503Orientation.signs box17503_7_gram3_right 0 0 8 10 (-146971197012410) true = box17503_7_gram9_right := by decide +kernel

private def box17503_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram9_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_7_gram10_run0 : Option (Grid 11) := box17503_7_gram10_run0Rows.map Grid.ofRows
private theorem box17503_7_gram10_run0_eq : (box17503_7_gram9_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_7_gram10_run0 := by decide +kernel

private theorem box17503_7_gram10_run : box17503_7_gram9_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_7_gram10_run0 :=
  box17503_7_gram10_run0_eq

private def box17503_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram10_run0 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram10_left : Option (Grid 11) := box17503_7_gram10_leftRows.map Grid.ofRows
private theorem box17503_7_gram10_left_eq : splitChild? row17503Orientation.signs box17503_7_gram10_run0 0 0 1 8 (50300022876450) false = box17503_7_gram10_left := by decide +kernel

private def box17503_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram10_run0 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram10_right : Option (Grid 11) := box17503_7_gram10_rightRows.map Grid.ofRows
private theorem box17503_7_gram10_right_eq : splitChild? row17503Orientation.signs box17503_7_gram10_run0 0 0 1 8 (50300022876450) true = box17503_7_gram10_right := by decide +kernel

private def box17503_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram10_left.bind (run row17503Orientation.signs 8 0x817387a1a821218082a5a28582a1a2404281a081a0414210408184a1a87187312180))).map Grid.toRows)
private def box17503_7_gram11_run0 : Option (Grid 11) := box17503_7_gram11_run0Rows.map Grid.ofRows
private theorem box17503_7_gram11_run0_eq : (box17503_7_gram10_left.bind (run row17503Orientation.signs 8 0x817387a1a821218082a5a28582a1a2404281a081a0414210408184a1a87187312180)) = box17503_7_gram11_run0 := by decide +kernel

private def box17503_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram11_run0.bind (run row17503Orientation.signs 8 0x817387a1a821218082a5a28582a1a2404281))).map Grid.toRows)
private def box17503_7_gram11_run8 : Option (Grid 11) := box17503_7_gram11_run8Rows.map Grid.ofRows
private theorem box17503_7_gram11_run8_eq : (box17503_7_gram11_run0.bind (run row17503Orientation.signs 8 0x817387a1a821218082a5a28582a1a2404281)) = box17503_7_gram11_run8 := by decide +kernel

private def box17503_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram11_run8.bind (run row17503Orientation.signs 1 0x8173))).map Grid.toRows)
private def box17503_7_gram11_run16 : Option (Grid 11) := box17503_7_gram11_run16Rows.map Grid.ofRows
private theorem box17503_7_gram11_run16_eq : (box17503_7_gram11_run8.bind (run row17503Orientation.signs 1 0x8173)) = box17503_7_gram11_run16 := by decide +kernel

private theorem box17503_7_gram11_run : box17503_7_gram10_left.bind (run row17503Orientation.signs 17 0x817387a1a821218082a5a28582a1a2404281a081a0414210408184a1a87187312180) = box17503_7_gram11_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x817387a1a821218082a5a28582a1a2404281a081a0414210408184a1a87187312180 box17503_7_gram11_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x817387a1a821218082a5a28582a1a2404281 box17503_7_gram11_run8_eq (box17503_7_gram11_run16_eq))

def box17503_7_gram11 : Tree 11 := .close 17 0x817387a1a821218082a5a28582a1a2404281a081a0414210408184a1a87187312180
private theorem box17503_7_gram11_checked : box17503_7_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram11_run (by decide +kernel)

private def box17503_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram10_right.bind (run row17503Orientation.signs 7 0x408184a0a0414081218084a18031))).map Grid.toRows)
private def box17503_7_gram12_run0 : Option (Grid 11) := box17503_7_gram12_run0Rows.map Grid.ofRows
private theorem box17503_7_gram12_run0_eq : (box17503_7_gram10_right.bind (run row17503Orientation.signs 7 0x408184a0a0414081218084a18031)) = box17503_7_gram12_run0 := by decide +kernel

private theorem box17503_7_gram12_run : box17503_7_gram10_right.bind (run row17503Orientation.signs 7 0x408184a0a0414081218084a18031) = box17503_7_gram12_run0 :=
  box17503_7_gram12_run0_eq

private def box17503_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram12_run0 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram12_left : Option (Grid 11) := box17503_7_gram12_leftRows.map Grid.ofRows
private theorem box17503_7_gram12_left_eq : splitChild? row17503Orientation.signs box17503_7_gram12_run0 0 0 1 10 (70943010843551) false = box17503_7_gram12_left := by decide +kernel

private def box17503_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram12_run0 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram12_right : Option (Grid 11) := box17503_7_gram12_rightRows.map Grid.ofRows
private theorem box17503_7_gram12_right_eq : splitChild? row17503Orientation.signs box17503_7_gram12_run0 0 0 1 10 (70943010843551) true = box17503_7_gram12_right := by decide +kernel

private def box17503_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram12_left.bind (run row17503Orientation.signs 8 0x428082a5a240428042814081421084a1a081))).map Grid.toRows)
private def box17503_7_gram13_run0 : Option (Grid 11) := box17503_7_gram13_run0Rows.map Grid.ofRows
private theorem box17503_7_gram13_run0_eq : (box17503_7_gram12_left.bind (run row17503Orientation.signs 8 0x428082a5a240428042814081421084a1a081)) = box17503_7_gram13_run0 := by decide +kernel

private def box17503_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram13_run0.bind (run row17503Orientation.signs 1 0x4280))).map Grid.toRows)
private def box17503_7_gram13_run8 : Option (Grid 11) := box17503_7_gram13_run8Rows.map Grid.ofRows
private theorem box17503_7_gram13_run8_eq : (box17503_7_gram13_run0.bind (run row17503Orientation.signs 1 0x4280)) = box17503_7_gram13_run8 := by decide +kernel

private theorem box17503_7_gram13_run : box17503_7_gram12_left.bind (run row17503Orientation.signs 9 0x428082a5a240428042814081421084a1a081) = box17503_7_gram13_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x428082a5a240428042814081421084a1a081 box17503_7_gram13_run0_eq (box17503_7_gram13_run8_eq)

private def box17503_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram13_run8 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram13_left : Option (Grid 11) := box17503_7_gram13_leftRows.map Grid.ofRows
private theorem box17503_7_gram13_left_eq : splitChild? row17503Orientation.signs box17503_7_gram13_run8 0 0 8 10 (-172313925735363) false = box17503_7_gram13_left := by decide +kernel

private def box17503_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram13_run8 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram13_right : Option (Grid 11) := box17503_7_gram13_rightRows.map Grid.ofRows
private theorem box17503_7_gram13_right_eq : splitChild? row17503Orientation.signs box17503_7_gram13_run8 0 0 8 10 (-172313925735363) true = box17503_7_gram13_right := by decide +kernel

private def box17503_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram13_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2818271a2414280218082a5a9849184718387a184a172a1a240))).map Grid.toRows)
private def box17503_7_gram14_run0 : Option (Grid 11) := box17503_7_gram14_run0Rows.map Grid.ofRows
private theorem box17503_7_gram14_run0_eq : (box17503_7_gram13_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2818271a2414280218082a5a9849184718387a184a172a1a240)) = box17503_7_gram14_run0 := by decide +kernel

private def box17503_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram14_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2818271a24142802180))).map Grid.toRows)
private def box17503_7_gram14_run8 : Option (Grid 11) := box17503_7_gram14_run8Rows.map Grid.ofRows
private theorem box17503_7_gram14_run8_eq : (box17503_7_gram14_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2818271a24142802180)) = box17503_7_gram14_run8 := by decide +kernel

private def box17503_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram14_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_7_gram14_run16 : Option (Grid 11) := box17503_7_gram14_run16Rows.map Grid.ofRows
private theorem box17503_7_gram14_run16_eq : (box17503_7_gram14_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_7_gram14_run16 := by decide +kernel

private theorem box17503_7_gram14_run : box17503_7_gram13_left.bind (run row17503Orientation.signs 17 0x927697a192a172a1a2818271a2414280218082a5a9849184718387a184a172a1a240) = box17503_7_gram14_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a1a2818271a2414280218082a5a9849184718387a184a172a1a240 box17503_7_gram14_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a2818271a24142802180 box17503_7_gram14_run8_eq (box17503_7_gram14_run16_eq))

def box17503_7_gram14 : Tree 11 := .close 17 0x927697a192a172a1a2818271a2414280218082a5a9849184718387a184a172a1a240
private theorem box17503_7_gram14_checked : box17503_7_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram14_run (by decide +kernel)

private def box17503_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram13_right.bind (run row17503Orientation.signs 8 0x321032a821a8a38782a5a28587a182a12180))).map Grid.toRows)
private def box17503_7_gram15_run0 : Option (Grid 11) := box17503_7_gram15_run0Rows.map Grid.ofRows
private theorem box17503_7_gram15_run0_eq : (box17503_7_gram13_right.bind (run row17503Orientation.signs 8 0x321032a821a8a38782a5a28587a182a12180)) = box17503_7_gram15_run0 := by decide +kernel

private def box17503_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram15_run0.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram15_run8 : Option (Grid 11) := box17503_7_gram15_run8Rows.map Grid.ofRows
private theorem box17503_7_gram15_run8_eq : (box17503_7_gram15_run0.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram15_run8 := by decide +kernel

private theorem box17503_7_gram15_run : box17503_7_gram13_right.bind (run row17503Orientation.signs 9 0x321032a821a8a38782a5a28587a182a12180) = box17503_7_gram15_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x321032a821a8a38782a5a28587a182a12180 box17503_7_gram15_run0_eq (box17503_7_gram15_run8_eq)

def box17503_7_gram15 : Tree 11 := .close 9 0x321032a821a8a38782a5a28587a182a12180
private theorem box17503_7_gram15_checked : box17503_7_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram15_run (by decide +kernel)

def box17503_7_gram13 : Tree 11 := .split 9 0x428082a5a240428042814081421084a1a081 8 10 (-172313925735363) box17503_7_gram14 box17503_7_gram15
private theorem box17503_7_gram13_checked : box17503_7_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram13_run box17503_7_gram13_left_eq box17503_7_gram13_right_eq box17503_7_gram14_checked box17503_7_gram15_checked

private def box17503_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram12_right.bind (run row17503Orientation.signs 8 0xa081a041904142804281408184a142a14210))).map Grid.toRows)
private def box17503_7_gram16_run0 : Option (Grid 11) := box17503_7_gram16_run0Rows.map Grid.ofRows
private theorem box17503_7_gram16_run0_eq : (box17503_7_gram12_right.bind (run row17503Orientation.signs 8 0xa081a041904142804281408184a142a14210)) = box17503_7_gram16_run0 := by decide +kernel

private def box17503_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram16_run0.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_7_gram16_run8 : Option (Grid 11) := box17503_7_gram16_run8Rows.map Grid.ofRows
private theorem box17503_7_gram16_run8_eq : (box17503_7_gram16_run0.bind (run row17503Orientation.signs 1 0xa081)) = box17503_7_gram16_run8 := by decide +kernel

private theorem box17503_7_gram16_run : box17503_7_gram12_right.bind (run row17503Orientation.signs 9 0xa081a041904142804281408184a142a14210) = box17503_7_gram16_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa081a041904142804281408184a142a14210 box17503_7_gram16_run0_eq (box17503_7_gram16_run8_eq)

private def box17503_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram16_run8 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram16_left : Option (Grid 11) := box17503_7_gram16_leftRows.map Grid.ofRows
private theorem box17503_7_gram16_left_eq : splitChild? row17503Orientation.signs box17503_7_gram16_run8 0 0 8 10 (-172313925735363) false = box17503_7_gram16_left := by decide +kernel

private def box17503_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram16_run8 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram16_right : Option (Grid 11) := box17503_7_gram16_rightRows.map Grid.ofRows
private theorem box17503_7_gram16_right_eq : splitChild? row17503Orientation.signs box17503_7_gram16_run8 0 0 8 10 (-172313925735363) true = box17503_7_gram16_right := by decide +kernel

private def box17503_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram16_left.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_7_gram17_run0 : Option (Grid 11) := box17503_7_gram17_run0Rows.map Grid.ofRows
private theorem box17503_7_gram17_run0_eq : (box17503_7_gram16_left.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_7_gram17_run0 := by decide +kernel

private theorem box17503_7_gram17_run : box17503_7_gram16_left.bind (run row17503Orientation.signs 1 0x84a0) = box17503_7_gram17_run0 :=
  box17503_7_gram17_run0_eq

private def box17503_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram17_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram17_left : Option (Grid 11) := box17503_7_gram17_leftRows.map Grid.ofRows
private theorem box17503_7_gram17_left_eq : splitChild? row17503Orientation.signs box17503_7_gram17_run0 0 0 1 8 (74859461473427) false = box17503_7_gram17_left := by decide +kernel

private def box17503_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram17_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram17_right : Option (Grid 11) := box17503_7_gram17_rightRows.map Grid.ofRows
private theorem box17503_7_gram17_right_eq : splitChild? row17503Orientation.signs box17503_7_gram17_run0 0 0 1 8 (74859461473427) true = box17503_7_gram17_right := by decide +kernel

private def box17503_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram17_left.bind (run row17503Orientation.signs 8 0x4296927697a192a17281a980428021806420908487a1a08140818031))).map Grid.toRows)
private def box17503_7_gram18_run0 : Option (Grid 11) := box17503_7_gram18_run0Rows.map Grid.ofRows
private theorem box17503_7_gram18_run0_eq : (box17503_7_gram17_left.bind (run row17503Orientation.signs 8 0x4296927697a192a17281a980428021806420908487a1a08140818031)) = box17503_7_gram18_run0 := by decide +kernel

private def box17503_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram18_run0.bind (run row17503Orientation.signs 6 0x4296927697a192a17281a980))).map Grid.toRows)
private def box17503_7_gram18_run8 : Option (Grid 11) := box17503_7_gram18_run8Rows.map Grid.ofRows
private theorem box17503_7_gram18_run8_eq : (box17503_7_gram18_run0.bind (run row17503Orientation.signs 6 0x4296927697a192a17281a980)) = box17503_7_gram18_run8 := by decide +kernel

private theorem box17503_7_gram18_run : box17503_7_gram17_left.bind (run row17503Orientation.signs 14 0x4296927697a192a17281a980428021806420908487a1a08140818031) = box17503_7_gram18_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x4296927697a192a17281a980428021806420908487a1a08140818031 box17503_7_gram18_run0_eq (box17503_7_gram18_run8_eq)

def box17503_7_gram18 : Tree 11 := .close 14 0x4296927697a192a17281a980428021806420908487a1a08140818031
private theorem box17503_7_gram18_checked : box17503_7_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram18_run (by decide +kernel)

private def box17503_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram17_right.bind (run row17503Orientation.signs 8 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280218082a5a28591849084a08140818031))).map Grid.toRows)
private def box17503_7_gram19_run0 : Option (Grid 11) := box17503_7_gram19_run0Rows.map Grid.ofRows
private theorem box17503_7_gram19_run0_eq : (box17503_7_gram17_right.bind (run row17503Orientation.signs 8 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280218082a5a28591849084a08140818031)) = box17503_7_gram19_run0 := by decide +kernel

private def box17503_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram19_run0.bind (run row17503Orientation.signs 8 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280))).map Grid.toRows)
private def box17503_7_gram19_run8 : Option (Grid 11) := box17503_7_gram19_run8Rows.map Grid.ofRows
private theorem box17503_7_gram19_run8_eq : (box17503_7_gram19_run0.bind (run row17503Orientation.signs 8 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280)) = box17503_7_gram19_run8 := by decide +kernel

private def box17503_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram19_run8.bind (run row17503Orientation.signs 6 0xa85282a1a271827121807296))).map Grid.toRows)
private def box17503_7_gram19_run16 : Option (Grid 11) := box17503_7_gram19_run16Rows.map Grid.ofRows
private theorem box17503_7_gram19_run16_eq : (box17503_7_gram19_run8.bind (run row17503Orientation.signs 6 0xa85282a1a271827121807296)) = box17503_7_gram19_run16 := by decide +kernel

private theorem box17503_7_gram19_run : box17503_7_gram17_right.bind (run row17503Orientation.signs 22 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280218082a5a28591849084a08140818031) = box17503_7_gram19_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280218082a5a28591849084a08140818031 box17503_7_gram19_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280 box17503_7_gram19_run8_eq (box17503_7_gram19_run16_eq))

def box17503_7_gram19 : Tree 11 := .close 22 0xa85282a1a271827121807296927682a592a497a172a1a241a9804280218082a5a28591849084a08140818031
private theorem box17503_7_gram19_checked : box17503_7_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram19_run (by decide +kernel)

def box17503_7_gram17 : Tree 11 := .split 1 0x84a0 1 8 (74859461473427) box17503_7_gram18 box17503_7_gram19
private theorem box17503_7_gram17_checked : box17503_7_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram17_run box17503_7_gram17_left_eq box17503_7_gram17_right_eq box17503_7_gram18_checked box17503_7_gram19_checked

private def box17503_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram16_right.bind (run row17503Orientation.signs 8 0x108380a2a08282a1218082a5a28582a1a240a081))).map Grid.toRows)
private def box17503_7_gram20_run0 : Option (Grid 11) := box17503_7_gram20_run0Rows.map Grid.ofRows
private theorem box17503_7_gram20_run0_eq : (box17503_7_gram16_right.bind (run row17503Orientation.signs 8 0x108380a2a08282a1218082a5a28582a1a240a081)) = box17503_7_gram20_run0 := by decide +kernel

private def box17503_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram20_run0.bind (run row17503Orientation.signs 2 0x108380a2))).map Grid.toRows)
private def box17503_7_gram20_run8 : Option (Grid 11) := box17503_7_gram20_run8Rows.map Grid.ofRows
private theorem box17503_7_gram20_run8_eq : (box17503_7_gram20_run0.bind (run row17503Orientation.signs 2 0x108380a2)) = box17503_7_gram20_run8 := by decide +kernel

private theorem box17503_7_gram20_run : box17503_7_gram16_right.bind (run row17503Orientation.signs 10 0x108380a2a08282a1218082a5a28582a1a240a081) = box17503_7_gram20_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x108380a2a08282a1218082a5a28582a1a240a081 box17503_7_gram20_run0_eq (box17503_7_gram20_run8_eq)

def box17503_7_gram20 : Tree 11 := .close 10 0x108380a2a08282a1218082a5a28582a1a240a081
private theorem box17503_7_gram20_checked : box17503_7_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram20_run (by decide +kernel)

def box17503_7_gram16 : Tree 11 := .split 9 0xa081a041904142804281408184a142a14210 8 10 (-172313925735363) box17503_7_gram17 box17503_7_gram20
private theorem box17503_7_gram16_checked : box17503_7_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram16_run box17503_7_gram16_left_eq box17503_7_gram16_right_eq box17503_7_gram17_checked box17503_7_gram20_checked

def box17503_7_gram12 : Tree 11 := .split 7 0x408184a0a0414081218084a18031 1 10 (70943010843551) box17503_7_gram13 box17503_7_gram16
private theorem box17503_7_gram12_checked : box17503_7_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram12_run box17503_7_gram12_left_eq box17503_7_gram12_right_eq box17503_7_gram13_checked box17503_7_gram16_checked

def box17503_7_gram10 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (50300022876450) box17503_7_gram11 box17503_7_gram12
private theorem box17503_7_gram10_checked : box17503_7_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram10_run box17503_7_gram10_left_eq box17503_7_gram10_right_eq box17503_7_gram11_checked box17503_7_gram12_checked

private theorem box17503_7_gram21_run : box17503_7_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram9_right

private def box17503_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram9_right 0 0 1 8 (53714645920033) false).map Grid.toRows)
private def box17503_7_gram21_left : Option (Grid 11) := box17503_7_gram21_leftRows.map Grid.ofRows
private theorem box17503_7_gram21_left_eq : splitChild? row17503Orientation.signs box17503_7_gram9_right 0 0 1 8 (53714645920033) false = box17503_7_gram21_left := by decide +kernel

private def box17503_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram9_right 0 0 1 8 (53714645920033) true).map Grid.toRows)
private def box17503_7_gram21_right : Option (Grid 11) := box17503_7_gram21_rightRows.map Grid.ofRows
private theorem box17503_7_gram21_right_eq : splitChild? row17503Orientation.signs box17503_7_gram9_right 0 0 1 8 (53714645920033) true = box17503_7_gram21_right := by decide +kernel

private def box17503_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram21_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_7_gram22_run0 : Option (Grid 11) := box17503_7_gram22_run0Rows.map Grid.ofRows
private theorem box17503_7_gram22_run0_eq : (box17503_7_gram21_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_7_gram22_run0 := by decide +kernel

private theorem box17503_7_gram22_run : box17503_7_gram21_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_7_gram22_run0 :=
  box17503_7_gram22_run0_eq

def box17503_7_gram22 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_7_gram22_checked : box17503_7_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram22_run (by decide +kernel)

private def box17503_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram21_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_7_gram23_run0 : Option (Grid 11) := box17503_7_gram23_run0Rows.map Grid.ofRows
private theorem box17503_7_gram23_run0_eq : (box17503_7_gram21_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_7_gram23_run0 := by decide +kernel

private theorem box17503_7_gram23_run : box17503_7_gram21_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_7_gram23_run0 :=
  box17503_7_gram23_run0_eq

private def box17503_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram23_run0 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram23_left : Option (Grid 11) := box17503_7_gram23_leftRows.map Grid.ofRows
private theorem box17503_7_gram23_left_eq : splitChild? row17503Orientation.signs box17503_7_gram23_run0 0 0 1 10 (70943010843551) false = box17503_7_gram23_left := by decide +kernel

private def box17503_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram23_run0 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram23_right : Option (Grid 11) := box17503_7_gram23_rightRows.map Grid.ofRows
private theorem box17503_7_gram23_right_eq : splitChild? row17503Orientation.signs box17503_7_gram23_run0 0 0 1 10 (70943010843551) true = box17503_7_gram23_right := by decide +kernel

private def box17503_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram23_left.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_7_gram24_run0 : Option (Grid 11) := box17503_7_gram24_run0Rows.map Grid.ofRows
private theorem box17503_7_gram24_run0_eq : (box17503_7_gram23_left.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_7_gram24_run0 := by decide +kernel

private theorem box17503_7_gram24_run : box17503_7_gram23_left.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_7_gram24_run0 :=
  box17503_7_gram24_run0_eq

def box17503_7_gram24 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_7_gram24_checked : box17503_7_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram24_run (by decide +kernel)

private def box17503_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram23_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_7_gram25_run0 : Option (Grid 11) := box17503_7_gram25_run0Rows.map Grid.ofRows
private theorem box17503_7_gram25_run0_eq : (box17503_7_gram23_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram25_run0 := by decide +kernel

private theorem box17503_7_gram25_run : box17503_7_gram23_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram25_run0 :=
  box17503_7_gram25_run0_eq

private def box17503_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram25_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram25_left : Option (Grid 11) := box17503_7_gram25_leftRows.map Grid.ofRows
private theorem box17503_7_gram25_left_eq : splitChild? row17503Orientation.signs box17503_7_gram25_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram25_left := by decide +kernel

private def box17503_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram25_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram25_right : Option (Grid 11) := box17503_7_gram25_rightRows.map Grid.ofRows
private theorem box17503_7_gram25_right_eq : splitChild? row17503Orientation.signs box17503_7_gram25_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram25_right := by decide +kernel

private def box17503_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram25_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_7_gram26_run0 : Option (Grid 11) := box17503_7_gram26_run0Rows.map Grid.ofRows
private theorem box17503_7_gram26_run0_eq : (box17503_7_gram25_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_7_gram26_run0 := by decide +kernel

private theorem box17503_7_gram26_run : box17503_7_gram25_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_7_gram26_run0 :=
  box17503_7_gram26_run0_eq

private def box17503_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram26_run0 0 0 1 8 (76566772995219) false).map Grid.toRows)
private def box17503_7_gram26_left : Option (Grid 11) := box17503_7_gram26_leftRows.map Grid.ofRows
private theorem box17503_7_gram26_left_eq : splitChild? row17503Orientation.signs box17503_7_gram26_run0 0 0 1 8 (76566772995219) false = box17503_7_gram26_left := by decide +kernel

private def box17503_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram26_run0 0 0 1 8 (76566772995219) true).map Grid.toRows)
private def box17503_7_gram26_right : Option (Grid 11) := box17503_7_gram26_rightRows.map Grid.ofRows
private theorem box17503_7_gram26_right_eq : splitChild? row17503Orientation.signs box17503_7_gram26_run0 0 0 1 8 (76566772995219) true = box17503_7_gram26_right := by decide +kernel

private def box17503_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram26_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_7_gram27_run0 : Option (Grid 11) := box17503_7_gram27_run0Rows.map Grid.ofRows
private theorem box17503_7_gram27_run0_eq : (box17503_7_gram26_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_7_gram27_run0 := by decide +kernel

private theorem box17503_7_gram27_run : box17503_7_gram26_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_7_gram27_run0 :=
  box17503_7_gram27_run0_eq

def box17503_7_gram27 : Tree 11 := .close 2 0x87a18731
private theorem box17503_7_gram27_checked : box17503_7_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram27_run (by decide +kernel)

private def box17503_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram26_right.bind (run row17503Orientation.signs 8 0xa2808270a250723070a850a8a087a085708350a287a1a0818031))).map Grid.toRows)
private def box17503_7_gram28_run0 : Option (Grid 11) := box17503_7_gram28_run0Rows.map Grid.ofRows
private theorem box17503_7_gram28_run0_eq : (box17503_7_gram26_right.bind (run row17503Orientation.signs 8 0xa2808270a250723070a850a8a087a085708350a287a1a0818031)) = box17503_7_gram28_run0 := by decide +kernel

private def box17503_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram28_run0.bind (run row17503Orientation.signs 5 0xa2808270a250723070a8))).map Grid.toRows)
private def box17503_7_gram28_run8 : Option (Grid 11) := box17503_7_gram28_run8Rows.map Grid.ofRows
private theorem box17503_7_gram28_run8_eq : (box17503_7_gram28_run0.bind (run row17503Orientation.signs 5 0xa2808270a250723070a8)) = box17503_7_gram28_run8 := by decide +kernel

private theorem box17503_7_gram28_run : box17503_7_gram26_right.bind (run row17503Orientation.signs 13 0xa2808270a250723070a850a8a087a085708350a287a1a0818031) = box17503_7_gram28_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa2808270a250723070a850a8a087a085708350a287a1a0818031 box17503_7_gram28_run0_eq (box17503_7_gram28_run8_eq)

def box17503_7_gram28 : Tree 11 := .close 13 0xa2808270a250723070a850a8a087a085708350a287a1a0818031
private theorem box17503_7_gram28_checked : box17503_7_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram28_run (by decide +kernel)

def box17503_7_gram26 : Tree 11 := .split 2 0x82a5a285 1 8 (76566772995219) box17503_7_gram27 box17503_7_gram28
private theorem box17503_7_gram26_checked : box17503_7_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram26_run box17503_7_gram26_left_eq box17503_7_gram26_right_eq box17503_7_gram27_checked box17503_7_gram28_checked

private def box17503_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram25_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_7_gram29_run0 : Option (Grid 11) := box17503_7_gram29_run0Rows.map Grid.ofRows
private theorem box17503_7_gram29_run0_eq : (box17503_7_gram25_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_7_gram29_run0 := by decide +kernel

private theorem box17503_7_gram29_run : box17503_7_gram25_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_7_gram29_run0 :=
  box17503_7_gram29_run0_eq

def box17503_7_gram29 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_7_gram29_checked : box17503_7_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram29_run (by decide +kernel)

def box17503_7_gram25 : Tree 11 := .split 1 0xa041 8 10 (-121628468289458) box17503_7_gram26 box17503_7_gram29
private theorem box17503_7_gram25_checked : box17503_7_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram25_run box17503_7_gram25_left_eq box17503_7_gram25_right_eq box17503_7_gram26_checked box17503_7_gram29_checked

def box17503_7_gram23 : Tree 11 := .split 2 0x408184a1 1 10 (70943010843551) box17503_7_gram24 box17503_7_gram25
private theorem box17503_7_gram23_checked : box17503_7_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram23_run box17503_7_gram23_left_eq box17503_7_gram23_right_eq box17503_7_gram24_checked box17503_7_gram25_checked

def box17503_7_gram21 : Tree 11 := .split 0 0x0 1 8 (53714645920033) box17503_7_gram22 box17503_7_gram23
private theorem box17503_7_gram21_checked : box17503_7_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram21_run box17503_7_gram21_left_eq box17503_7_gram21_right_eq box17503_7_gram22_checked box17503_7_gram23_checked

def box17503_7_gram9 : Tree 11 := .split 0 0x0 8 10 (-146971197012410) box17503_7_gram10 box17503_7_gram21
private theorem box17503_7_gram9_checked : box17503_7_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram9_run box17503_7_gram9_left_eq box17503_7_gram9_right_eq box17503_7_gram10_checked box17503_7_gram21_checked

def box17503_7_gram3 : Tree 11 := .split 1 0x8731 1 10 (45600282120599) box17503_7_gram4 box17503_7_gram9
theorem box17503_7_gram3_checked : box17503_7_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram3_run box17503_7_gram3_left_eq box17503_7_gram3_right_eq box17503_7_gram4_checked box17503_7_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
