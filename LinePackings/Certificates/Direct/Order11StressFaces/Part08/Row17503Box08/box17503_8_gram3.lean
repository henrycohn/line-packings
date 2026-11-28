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
private def box17503_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_8_gram3_run0 : Option (Grid 11) := box17503_8_gram3_run0Rows.map Grid.ofRows
private theorem box17503_8_gram3_run0_eq : (box17503_8_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_8_gram3_run0 := by decide +kernel

private theorem box17503_8_gram3_run : box17503_8_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_8_gram3_run0 :=
  box17503_8_gram3_run0_eq

private def box17503_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram3_run0 0 0 1 10 (46612339976207) false).map Grid.toRows)
private def box17503_8_gram3_left : Option (Grid 11) := box17503_8_gram3_leftRows.map Grid.ofRows
private theorem box17503_8_gram3_left_eq : splitChild? row17503Orientation.signs box17503_8_gram3_run0 0 0 1 10 (46612339976207) false = box17503_8_gram3_left := by decide +kernel

private def box17503_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram3_run0 0 0 1 10 (46612339976207) true).map Grid.toRows)
private def box17503_8_gram3_right : Option (Grid 11) := box17503_8_gram3_rightRows.map Grid.ofRows
private theorem box17503_8_gram3_right_eq : splitChild? row17503Orientation.signs box17503_8_gram3_run0 0 0 1 10 (46612339976207) true = box17503_8_gram3_right := by decide +kernel

private def box17503_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram3_left.bind (run row17503Orientation.signs 5 0xa041408182a584a1a871))).map Grid.toRows)
private def box17503_8_gram4_run0 : Option (Grid 11) := box17503_8_gram4_run0Rows.map Grid.ofRows
private theorem box17503_8_gram4_run0_eq : (box17503_8_gram3_left.bind (run row17503Orientation.signs 5 0xa041408182a584a1a871)) = box17503_8_gram4_run0 := by decide +kernel

private theorem box17503_8_gram4_run : box17503_8_gram3_left.bind (run row17503Orientation.signs 5 0xa041408182a584a1a871) = box17503_8_gram4_run0 :=
  box17503_8_gram4_run0_eq

private def box17503_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram4_run0 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram4_left : Option (Grid 11) := box17503_8_gram4_leftRows.map Grid.ofRows
private theorem box17503_8_gram4_left_eq : splitChild? row17503Orientation.signs box17503_8_gram4_run0 0 0 1 8 (51238083071855) false = box17503_8_gram4_left := by decide +kernel

private def box17503_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram4_run0 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram4_right : Option (Grid 11) := box17503_8_gram4_rightRows.map Grid.ofRows
private theorem box17503_8_gram4_right_eq : splitChild? row17503Orientation.signs box17503_8_gram4_run0 0 0 1 8 (51238083071855) true = box17503_8_gram4_right := by decide +kernel

private def box17503_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_8_gram5_run0 : Option (Grid 11) := box17503_8_gram5_run0Rows.map Grid.ofRows
private theorem box17503_8_gram5_run0_eq : (box17503_8_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_8_gram5_run0 := by decide +kernel

private theorem box17503_8_gram5_run : box17503_8_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_8_gram5_run0 :=
  box17503_8_gram5_run0_eq

def box17503_8_gram5 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_8_gram5_checked : box17503_8_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram5_run (by decide +kernel)

private theorem box17503_8_gram6_run : box17503_8_gram4_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram4_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram4_right

private def box17503_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram4_right 0 0 8 10 (-153777144285500) false).map Grid.toRows)
private def box17503_8_gram6_left : Option (Grid 11) := box17503_8_gram6_leftRows.map Grid.ofRows
private theorem box17503_8_gram6_left_eq : splitChild? row17503Orientation.signs box17503_8_gram4_right 0 0 8 10 (-153777144285500) false = box17503_8_gram6_left := by decide +kernel

private def box17503_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram4_right 0 0 8 10 (-153777144285500) true).map Grid.toRows)
private def box17503_8_gram6_right : Option (Grid 11) := box17503_8_gram6_rightRows.map Grid.ofRows
private theorem box17503_8_gram6_right_eq : splitChild? row17503Orientation.signs box17503_8_gram4_right 0 0 8 10 (-153777144285500) true = box17503_8_gram6_right := by decide +kernel

private def box17503_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram6_left.bind (run row17503Orientation.signs 8 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a371827187318031a38782a5a28571837083817387a1))).map Grid.toRows)
private def box17503_8_gram7_run0 : Option (Grid 11) := box17503_8_gram7_run0Rows.map Grid.ofRows
private theorem box17503_8_gram7_run0_eq : (box17503_8_gram6_left.bind (run row17503Orientation.signs 8 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a371827187318031a38782a5a28571837083817387a1)) = box17503_8_gram7_run0 := by decide +kernel

private def box17503_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram7_run0.bind (run row17503Orientation.signs 8 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a37182718731))).map Grid.toRows)
private def box17503_8_gram7_run8 : Option (Grid 11) := box17503_8_gram7_run8Rows.map Grid.ofRows
private theorem box17503_8_gram7_run8_eq : (box17503_8_gram7_run0.bind (run row17503Orientation.signs 8 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a37182718731)) = box17503_8_gram7_run8 := by decide +kernel

private def box17503_8_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram7_run8.bind (run row17503Orientation.signs 8 0x8520821021a950a8a187927682a5a285a984a07350a297a1))).map Grid.toRows)
private def box17503_8_gram7_run16 : Option (Grid 11) := box17503_8_gram7_run16Rows.map Grid.ofRows
private theorem box17503_8_gram7_run16_eq : (box17503_8_gram7_run8.bind (run row17503Orientation.signs 8 0x8520821021a950a8a187927682a5a285a984a07350a297a1)) = box17503_8_gram7_run16 := by decide +kernel

private def box17503_8_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram7_run16.bind (run row17503Orientation.signs 4 0x8520821021a950a8))).map Grid.toRows)
private def box17503_8_gram7_run24 : Option (Grid 11) := box17503_8_gram7_run24Rows.map Grid.ofRows
private theorem box17503_8_gram7_run24_eq : (box17503_8_gram7_run16.bind (run row17503Orientation.signs 4 0x8520821021a950a8)) = box17503_8_gram7_run24 := by decide +kernel

private theorem box17503_8_gram7_run : box17503_8_gram6_left.bind (run row17503Orientation.signs 28 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a371827187318031a38782a5a28571837083817387a1) = box17503_8_gram7_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a371827187318031a38782a5a28571837083817387a1 box17503_8_gram7_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a37182718731 box17503_8_gram7_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8520821021a950a8a187927682a5a285a984a07350a297a1 box17503_8_gram7_run16_eq (box17503_8_gram7_run24_eq)))

def box17503_8_gram7 : Tree 11 := .close 28 0x8520821021a950a8a187927682a5a285a984a07350a297a184a1a9817281a081a871a371827187318031a38782a5a28571837083817387a1
private theorem box17503_8_gram7_checked : box17503_8_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram7_run (by decide +kernel)

private def box17503_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram6_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_8_gram8_run0 : Option (Grid 11) := box17503_8_gram8_run0Rows.map Grid.ofRows
private theorem box17503_8_gram8_run0_eq : (box17503_8_gram6_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_8_gram8_run0 := by decide +kernel

private theorem box17503_8_gram8_run : box17503_8_gram6_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_8_gram8_run0 :=
  box17503_8_gram8_run0_eq

def box17503_8_gram8 : Tree 11 := .close 1 0x87a1
private theorem box17503_8_gram8_checked : box17503_8_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram8_run (by decide +kernel)

def box17503_8_gram6 : Tree 11 := .split 0 0x0 8 10 (-153777144285500) box17503_8_gram7 box17503_8_gram8
private theorem box17503_8_gram6_checked : box17503_8_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram6_run box17503_8_gram6_left_eq box17503_8_gram6_right_eq box17503_8_gram7_checked box17503_8_gram8_checked

def box17503_8_gram4 : Tree 11 := .split 5 0xa041408182a584a1a871 1 8 (51238083071855) box17503_8_gram5 box17503_8_gram6
private theorem box17503_8_gram4_checked : box17503_8_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram4_run box17503_8_gram4_left_eq box17503_8_gram4_right_eq box17503_8_gram5_checked box17503_8_gram6_checked

private theorem box17503_8_gram9_run : box17503_8_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram3_right

private def box17503_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram3_right 0 0 8 10 (-147595126341609) false).map Grid.toRows)
private def box17503_8_gram9_left : Option (Grid 11) := box17503_8_gram9_leftRows.map Grid.ofRows
private theorem box17503_8_gram9_left_eq : splitChild? row17503Orientation.signs box17503_8_gram3_right 0 0 8 10 (-147595126341609) false = box17503_8_gram9_left := by decide +kernel

private def box17503_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram3_right 0 0 8 10 (-147595126341609) true).map Grid.toRows)
private def box17503_8_gram9_right : Option (Grid 11) := box17503_8_gram9_rightRows.map Grid.ofRows
private theorem box17503_8_gram9_right_eq : splitChild? row17503Orientation.signs box17503_8_gram3_right 0 0 8 10 (-147595126341609) true = box17503_8_gram9_right := by decide +kernel

private def box17503_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram9_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_8_gram10_run0 : Option (Grid 11) := box17503_8_gram10_run0Rows.map Grid.ofRows
private theorem box17503_8_gram10_run0_eq : (box17503_8_gram9_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5)) = box17503_8_gram10_run0 := by decide +kernel

private theorem box17503_8_gram10_run : box17503_8_gram9_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5) = box17503_8_gram10_run0 :=
  box17503_8_gram10_run0_eq

private def box17503_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram10_run0 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram10_left : Option (Grid 11) := box17503_8_gram10_leftRows.map Grid.ofRows
private theorem box17503_8_gram10_left_eq : splitChild? row17503Orientation.signs box17503_8_gram10_run0 0 0 1 8 (51238083071855) false = box17503_8_gram10_left := by decide +kernel

private def box17503_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram10_run0 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram10_right : Option (Grid 11) := box17503_8_gram10_rightRows.map Grid.ofRows
private theorem box17503_8_gram10_right_eq : splitChild? row17503Orientation.signs box17503_8_gram10_run0 0 0 1 8 (51238083071855) true = box17503_8_gram10_right := by decide +kernel

private def box17503_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram10_left.bind (run row17503Orientation.signs 7 0xa081a0414210408184a187312180))).map Grid.toRows)
private def box17503_8_gram11_run0 : Option (Grid 11) := box17503_8_gram11_run0Rows.map Grid.ofRows
private theorem box17503_8_gram11_run0_eq : (box17503_8_gram10_left.bind (run row17503Orientation.signs 7 0xa081a0414210408184a187312180)) = box17503_8_gram11_run0 := by decide +kernel

private theorem box17503_8_gram11_run : box17503_8_gram10_left.bind (run row17503Orientation.signs 7 0xa081a0414210408184a187312180) = box17503_8_gram11_run0 :=
  box17503_8_gram11_run0_eq

private def box17503_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram11_run0 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram11_left : Option (Grid 11) := box17503_8_gram11_leftRows.map Grid.ofRows
private theorem box17503_8_gram11_left_eq : splitChild? row17503Orientation.signs box17503_8_gram11_run0 0 0 1 10 (71858036567557) false = box17503_8_gram11_left := by decide +kernel

private def box17503_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram11_run0 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram11_right : Option (Grid 11) := box17503_8_gram11_rightRows.map Grid.ofRows
private theorem box17503_8_gram11_right_eq : splitChild? row17503Orientation.signs box17503_8_gram11_run0 0 0 1 10 (71858036567557) true = box17503_8_gram11_right := by decide +kernel

private def box17503_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram11_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_8_gram12_run0 : Option (Grid 11) := box17503_8_gram12_run0Rows.map Grid.ofRows
private theorem box17503_8_gram12_run0_eq : (box17503_8_gram11_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_8_gram12_run0 := by decide +kernel

private theorem box17503_8_gram12_run : box17503_8_gram11_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_8_gram12_run0 :=
  box17503_8_gram12_run0_eq

def box17503_8_gram12 : Tree 11 := .close 1 0x87a1
private theorem box17503_8_gram12_checked : box17503_8_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram12_run (by decide +kernel)

private def box17503_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram11_right.bind (run row17503Orientation.signs 8 0x817387a1a821218082a5a28582a1a240428184a1))).map Grid.toRows)
private def box17503_8_gram13_run0 : Option (Grid 11) := box17503_8_gram13_run0Rows.map Grid.ofRows
private theorem box17503_8_gram13_run0_eq : (box17503_8_gram11_right.bind (run row17503Orientation.signs 8 0x817387a1a821218082a5a28582a1a240428184a1)) = box17503_8_gram13_run0 := by decide +kernel

private def box17503_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram13_run0.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_8_gram13_run8 : Option (Grid 11) := box17503_8_gram13_run8Rows.map Grid.ofRows
private theorem box17503_8_gram13_run8_eq : (box17503_8_gram13_run0.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_8_gram13_run8 := by decide +kernel

private theorem box17503_8_gram13_run : box17503_8_gram11_right.bind (run row17503Orientation.signs 10 0x817387a1a821218082a5a28582a1a240428184a1) = box17503_8_gram13_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x817387a1a821218082a5a28582a1a240428184a1 box17503_8_gram13_run0_eq (box17503_8_gram13_run8_eq)

def box17503_8_gram13 : Tree 11 := .close 10 0x817387a1a821218082a5a28582a1a240428184a1
private theorem box17503_8_gram13_checked : box17503_8_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram13_run (by decide +kernel)

def box17503_8_gram11 : Tree 11 := .split 7 0xa081a0414210408184a187312180 1 10 (71858036567557) box17503_8_gram12 box17503_8_gram13
private theorem box17503_8_gram11_checked : box17503_8_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram11_run box17503_8_gram11_left_eq box17503_8_gram11_right_eq box17503_8_gram12_checked box17503_8_gram13_checked

private def box17503_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram10_right.bind (run row17503Orientation.signs 8 0x408184a0408184a0a04132104081218084a18031))).map Grid.toRows)
private def box17503_8_gram14_run0 : Option (Grid 11) := box17503_8_gram14_run0Rows.map Grid.ofRows
private theorem box17503_8_gram14_run0_eq : (box17503_8_gram10_right.bind (run row17503Orientation.signs 8 0x408184a0408184a0a04132104081218084a18031)) = box17503_8_gram14_run0 := by decide +kernel

private def box17503_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram14_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_8_gram14_run8 : Option (Grid 11) := box17503_8_gram14_run8Rows.map Grid.ofRows
private theorem box17503_8_gram14_run8_eq : (box17503_8_gram14_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_8_gram14_run8 := by decide +kernel

private theorem box17503_8_gram14_run : box17503_8_gram10_right.bind (run row17503Orientation.signs 10 0x408184a0408184a0a04132104081218084a18031) = box17503_8_gram14_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a0408184a0a04132104081218084a18031 box17503_8_gram14_run0_eq (box17503_8_gram14_run8_eq)

private def box17503_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram14_run8 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram14_left : Option (Grid 11) := box17503_8_gram14_leftRows.map Grid.ofRows
private theorem box17503_8_gram14_left_eq : splitChild? row17503Orientation.signs box17503_8_gram14_run8 0 0 1 10 (71858036567557) false = box17503_8_gram14_left := by decide +kernel

private def box17503_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram14_run8 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram14_right : Option (Grid 11) := box17503_8_gram14_rightRows.map Grid.ofRows
private theorem box17503_8_gram14_right_eq : splitChild? row17503Orientation.signs box17503_8_gram14_run8 0 0 1 10 (71858036567557) true = box17503_8_gram14_right := by decide +kernel

private def box17503_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram14_left.bind (run row17503Orientation.signs 3 0x4281421084a1))).map Grid.toRows)
private def box17503_8_gram15_run0 : Option (Grid 11) := box17503_8_gram15_run0Rows.map Grid.ofRows
private theorem box17503_8_gram15_run0_eq : (box17503_8_gram14_left.bind (run row17503Orientation.signs 3 0x4281421084a1)) = box17503_8_gram15_run0 := by decide +kernel

private theorem box17503_8_gram15_run : box17503_8_gram14_left.bind (run row17503Orientation.signs 3 0x4281421084a1) = box17503_8_gram15_run0 :=
  box17503_8_gram15_run0_eq

private def box17503_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram15_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram15_left : Option (Grid 11) := box17503_8_gram15_leftRows.map Grid.ofRows
private theorem box17503_8_gram15_left_eq : splitChild? row17503Orientation.signs box17503_8_gram15_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram15_left := by decide +kernel

private def box17503_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram15_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram15_right : Option (Grid 11) := box17503_8_gram15_rightRows.map Grid.ofRows
private theorem box17503_8_gram15_right_eq : splitChild? row17503Orientation.signs box17503_8_gram15_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram15_right := by decide +kernel

private def box17503_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram15_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a497a182a182714280a98487a184a1))).map Grid.toRows)
private def box17503_8_gram16_run0 : Option (Grid 11) := box17503_8_gram16_run0Rows.map Grid.ofRows
private theorem box17503_8_gram16_run0_eq : (box17503_8_gram15_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a497a182a182714280a98487a184a1)) = box17503_8_gram16_run0 := by decide +kernel

private def box17503_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram16_run0.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285))).map Grid.toRows)
private def box17503_8_gram16_run8 : Option (Grid 11) := box17503_8_gram16_run8Rows.map Grid.ofRows
private theorem box17503_8_gram16_run8_eq : (box17503_8_gram16_run0.bind (run row17503Orientation.signs 5 0x21a72187729682a5a285)) = box17503_8_gram16_run8 := by decide +kernel

private theorem box17503_8_gram16_run : box17503_8_gram15_left.bind (run row17503Orientation.signs 13 0x21a72187729682a5a28592a497a182a182714280a98487a184a1) = box17503_8_gram16_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x21a72187729682a5a28592a497a182a182714280a98487a184a1 box17503_8_gram16_run0_eq (box17503_8_gram16_run8_eq)

def box17503_8_gram16 : Tree 11 := .close 13 0x21a72187729682a5a28592a497a182a182714280a98487a184a1
private theorem box17503_8_gram16_checked : box17503_8_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram16_run (by decide +kernel)

private def box17503_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram15_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1))).map Grid.toRows)
private def box17503_8_gram17_run0 : Option (Grid 11) := box17503_8_gram17_run0Rows.map Grid.ofRows
private theorem box17503_8_gram17_run0_eq : (box17503_8_gram15_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1)) = box17503_8_gram17_run0 := by decide +kernel

private theorem box17503_8_gram17_run : box17503_8_gram15_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1) = box17503_8_gram17_run0 :=
  box17503_8_gram17_run0_eq

def box17503_8_gram17 : Tree 11 := .close 8 0x312032a821a8a38782a5a28587a182a1
private theorem box17503_8_gram17_checked : box17503_8_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram17_run (by decide +kernel)

def box17503_8_gram15 : Tree 11 := .split 3 0x4281421084a1 8 10 (-172840822932960) box17503_8_gram16 box17503_8_gram17
private theorem box17503_8_gram15_checked : box17503_8_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram15_run box17503_8_gram15_left_eq box17503_8_gram15_right_eq box17503_8_gram16_checked box17503_8_gram17_checked

private def box17503_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram14_right.bind (run row17503Orientation.signs 8 0x4280a081a04190414281408184a142a14210))).map Grid.toRows)
private def box17503_8_gram18_run0 : Option (Grid 11) := box17503_8_gram18_run0Rows.map Grid.ofRows
private theorem box17503_8_gram18_run0_eq : (box17503_8_gram14_right.bind (run row17503Orientation.signs 8 0x4280a081a04190414281408184a142a14210)) = box17503_8_gram18_run0 := by decide +kernel

private def box17503_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram18_run0.bind (run row17503Orientation.signs 1 0x4280))).map Grid.toRows)
private def box17503_8_gram18_run8 : Option (Grid 11) := box17503_8_gram18_run8Rows.map Grid.ofRows
private theorem box17503_8_gram18_run8_eq : (box17503_8_gram18_run0.bind (run row17503Orientation.signs 1 0x4280)) = box17503_8_gram18_run8 := by decide +kernel

private theorem box17503_8_gram18_run : box17503_8_gram14_right.bind (run row17503Orientation.signs 9 0x4280a081a04190414281408184a142a14210) = box17503_8_gram18_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4280a081a04190414281408184a142a14210 box17503_8_gram18_run0_eq (box17503_8_gram18_run8_eq)

private def box17503_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram18_run8 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram18_left : Option (Grid 11) := box17503_8_gram18_leftRows.map Grid.ofRows
private theorem box17503_8_gram18_left_eq : splitChild? row17503Orientation.signs box17503_8_gram18_run8 0 0 8 10 (-172840822932960) false = box17503_8_gram18_left := by decide +kernel

private def box17503_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram18_run8 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram18_right : Option (Grid 11) := box17503_8_gram18_rightRows.map Grid.ofRows
private theorem box17503_8_gram18_right_eq : splitChild? row17503Orientation.signs box17503_8_gram18_run8 0 0 8 10 (-172840822932960) true = box17503_8_gram18_right := by decide +kernel

private def box17503_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram18_left.bind (run row17503Orientation.signs 2 0x428084a0))).map Grid.toRows)
private def box17503_8_gram19_run0 : Option (Grid 11) := box17503_8_gram19_run0Rows.map Grid.ofRows
private theorem box17503_8_gram19_run0_eq : (box17503_8_gram18_left.bind (run row17503Orientation.signs 2 0x428084a0)) = box17503_8_gram19_run0 := by decide +kernel

private theorem box17503_8_gram19_run : box17503_8_gram18_left.bind (run row17503Orientation.signs 2 0x428084a0) = box17503_8_gram19_run0 :=
  box17503_8_gram19_run0_eq

private def box17503_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram19_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram19_left : Option (Grid 11) := box17503_8_gram19_leftRows.map Grid.ofRows
private theorem box17503_8_gram19_left_eq : splitChild? row17503Orientation.signs box17503_8_gram19_run0 0 0 1 8 (75712822480597) false = box17503_8_gram19_left := by decide +kernel

private def box17503_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram19_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram19_right : Option (Grid 11) := box17503_8_gram19_rightRows.map Grid.ofRows
private theorem box17503_8_gram19_right_eq : splitChild? row17503Orientation.signs box17503_8_gram19_run0 0 0 1 8 (75712822480597) true = box17503_8_gram19_right := by decide +kernel

private def box17503_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram19_left.bind (run row17503Orientation.signs 8 0x4296927697a192a1a28172818271a241428021806420a984918487a140818031))).map Grid.toRows)
private def box17503_8_gram20_run0 : Option (Grid 11) := box17503_8_gram20_run0Rows.map Grid.ofRows
private theorem box17503_8_gram20_run0_eq : (box17503_8_gram19_left.bind (run row17503Orientation.signs 8 0x4296927697a192a1a28172818271a241428021806420a984918487a140818031)) = box17503_8_gram20_run0 := by decide +kernel

private def box17503_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram20_run0.bind (run row17503Orientation.signs 8 0x4296927697a192a1a28172818271a241))).map Grid.toRows)
private def box17503_8_gram20_run8 : Option (Grid 11) := box17503_8_gram20_run8Rows.map Grid.ofRows
private theorem box17503_8_gram20_run8_eq : (box17503_8_gram20_run0.bind (run row17503Orientation.signs 8 0x4296927697a192a1a28172818271a241)) = box17503_8_gram20_run8 := by decide +kernel

private theorem box17503_8_gram20_run : box17503_8_gram19_left.bind (run row17503Orientation.signs 16 0x4296927697a192a1a28172818271a241428021806420a984918487a140818031) = box17503_8_gram20_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4296927697a192a1a28172818271a241428021806420a984918487a140818031 box17503_8_gram20_run0_eq (box17503_8_gram20_run8_eq)

def box17503_8_gram20 : Tree 11 := .close 16 0x4296927697a192a1a28172818271a241428021806420a984918487a140818031
private theorem box17503_8_gram20_checked : box17503_8_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram20_run (by decide +kernel)

private def box17503_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram19_right.bind (run row17503Orientation.signs 8 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a882a5a28591849084a081408182318031))).map Grid.toRows)
private def box17503_8_gram21_run0 : Option (Grid 11) := box17503_8_gram21_run0Rows.map Grid.ofRows
private theorem box17503_8_gram21_run0_eq : (box17503_8_gram19_right.bind (run row17503Orientation.signs 8 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a882a5a28591849084a081408182318031)) = box17503_8_gram21_run0 := by decide +kernel

private def box17503_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram21_run0.bind (run row17503Orientation.signs 8 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a8))).map Grid.toRows)
private def box17503_8_gram21_run8 : Option (Grid 11) := box17503_8_gram21_run8Rows.map Grid.ofRows
private theorem box17503_8_gram21_run8_eq : (box17503_8_gram21_run0.bind (run row17503Orientation.signs 8 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a8)) = box17503_8_gram21_run8 := by decide +kernel

private def box17503_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram21_run8.bind (run row17503Orientation.signs 8 0xa08550a2a0825082a852a05282a1a27182712180729682a5))).map Grid.toRows)
private def box17503_8_gram21_run16 : Option (Grid 11) := box17503_8_gram21_run16Rows.map Grid.ofRows
private theorem box17503_8_gram21_run16_eq : (box17503_8_gram21_run8.bind (run row17503Orientation.signs 8 0xa08550a2a0825082a852a05282a1a27182712180729682a5)) = box17503_8_gram21_run16 := by decide +kernel

private def box17503_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram21_run16.bind (run row17503Orientation.signs 4 0xa08550a2a0825082))).map Grid.toRows)
private def box17503_8_gram21_run24 : Option (Grid 11) := box17503_8_gram21_run24Rows.map Grid.ofRows
private theorem box17503_8_gram21_run24_eq : (box17503_8_gram21_run16.bind (run row17503Orientation.signs 4 0xa08550a2a0825082)) = box17503_8_gram21_run24 := by decide +kernel

private theorem box17503_8_gram21_run : box17503_8_gram19_right.bind (run row17503Orientation.signs 28 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a882a5a28591849084a081408182318031) = box17503_8_gram21_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a882a5a28591849084a081408182318031 box17503_8_gram21_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a8 box17503_8_gram21_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa08550a2a0825082a852a05282a1a27182712180729682a5 box17503_8_gram21_run16_eq (box17503_8_gram21_run24_eq)))

def box17503_8_gram21 : Tree 11 := .close 28 0xa08550a2a0825082a852a05282a1a27182712180729682a5a28592a48254543297a1a980428050a882a5a28591849084a081408182318031
private theorem box17503_8_gram21_checked : box17503_8_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram21_run (by decide +kernel)

def box17503_8_gram19 : Tree 11 := .split 2 0x428084a0 1 8 (75712822480597) box17503_8_gram20 box17503_8_gram21
private theorem box17503_8_gram19_checked : box17503_8_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram19_run box17503_8_gram19_left_eq box17503_8_gram19_right_eq box17503_8_gram20_checked box17503_8_gram21_checked

private def box17503_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram18_right.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a081803181a2218082a5a28582a12180a240428082a584a0a240a081))).map Grid.toRows)
private def box17503_8_gram22_run0 : Option (Grid 11) := box17503_8_gram22_run0Rows.map Grid.ofRows
private theorem box17503_8_gram22_run0_eq : (box17503_8_gram18_right.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a081803181a2218082a5a28582a12180a240428082a584a0a240a081)) = box17503_8_gram22_run0 := by decide +kernel

private def box17503_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram22_run0.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a081803181a2218082a5a285))).map Grid.toRows)
private def box17503_8_gram22_run8 : Option (Grid 11) := box17503_8_gram22_run8Rows.map Grid.ofRows
private theorem box17503_8_gram22_run8_eq : (box17503_8_gram22_run0.bind (run row17503Orientation.signs 8 0x108380a2a08282a1a081803181a2218082a5a285)) = box17503_8_gram22_run8 := by decide +kernel

private def box17503_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram22_run8.bind (run row17503Orientation.signs 2 0x108380a2))).map Grid.toRows)
private def box17503_8_gram22_run16 : Option (Grid 11) := box17503_8_gram22_run16Rows.map Grid.ofRows
private theorem box17503_8_gram22_run16_eq : (box17503_8_gram22_run8.bind (run row17503Orientation.signs 2 0x108380a2)) = box17503_8_gram22_run16 := by decide +kernel

private theorem box17503_8_gram22_run : box17503_8_gram18_right.bind (run row17503Orientation.signs 18 0x108380a2a08282a1a081803181a2218082a5a28582a12180a240428082a584a0a240a081) = box17503_8_gram22_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x108380a2a08282a1a081803181a2218082a5a28582a12180a240428082a584a0a240a081 box17503_8_gram22_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x108380a2a08282a1a081803181a2218082a5a285 box17503_8_gram22_run8_eq (box17503_8_gram22_run16_eq))

def box17503_8_gram22 : Tree 11 := .close 18 0x108380a2a08282a1a081803181a2218082a5a28582a12180a240428082a584a0a240a081
private theorem box17503_8_gram22_checked : box17503_8_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram22_run (by decide +kernel)

def box17503_8_gram18 : Tree 11 := .split 9 0x4280a081a04190414281408184a142a14210 8 10 (-172840822932960) box17503_8_gram19 box17503_8_gram22
private theorem box17503_8_gram18_checked : box17503_8_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram18_run box17503_8_gram18_left_eq box17503_8_gram18_right_eq box17503_8_gram19_checked box17503_8_gram22_checked

def box17503_8_gram14 : Tree 11 := .split 10 0x408184a0408184a0a04132104081218084a18031 1 10 (71858036567557) box17503_8_gram15 box17503_8_gram18
private theorem box17503_8_gram14_checked : box17503_8_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram14_run box17503_8_gram14_left_eq box17503_8_gram14_right_eq box17503_8_gram15_checked box17503_8_gram18_checked

def box17503_8_gram10 : Tree 11 := .split 6 0xa28582a5a28582a5a28582a5 1 8 (51238083071855) box17503_8_gram11 box17503_8_gram14
private theorem box17503_8_gram10_checked : box17503_8_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram10_run box17503_8_gram10_left_eq box17503_8_gram10_right_eq box17503_8_gram11_checked box17503_8_gram14_checked

private theorem box17503_8_gram23_run : box17503_8_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram9_right

private def box17503_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram9_right 0 0 1 8 (52639924681137) false).map Grid.toRows)
private def box17503_8_gram23_left : Option (Grid 11) := box17503_8_gram23_leftRows.map Grid.ofRows
private theorem box17503_8_gram23_left_eq : splitChild? row17503Orientation.signs box17503_8_gram9_right 0 0 1 8 (52639924681137) false = box17503_8_gram23_left := by decide +kernel

private def box17503_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram9_right 0 0 1 8 (52639924681137) true).map Grid.toRows)
private def box17503_8_gram23_right : Option (Grid 11) := box17503_8_gram23_rightRows.map Grid.ofRows
private theorem box17503_8_gram23_right_eq : splitChild? row17503Orientation.signs box17503_8_gram9_right 0 0 1 8 (52639924681137) true = box17503_8_gram23_right := by decide +kernel

private def box17503_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram23_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_8_gram24_run0 : Option (Grid 11) := box17503_8_gram24_run0Rows.map Grid.ofRows
private theorem box17503_8_gram24_run0_eq : (box17503_8_gram23_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_8_gram24_run0 := by decide +kernel

private theorem box17503_8_gram24_run : box17503_8_gram23_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_8_gram24_run0 :=
  box17503_8_gram24_run0_eq

def box17503_8_gram24 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_8_gram24_checked : box17503_8_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram24_run (by decide +kernel)

private def box17503_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram23_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_8_gram25_run0 : Option (Grid 11) := box17503_8_gram25_run0Rows.map Grid.ofRows
private theorem box17503_8_gram25_run0_eq : (box17503_8_gram23_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_8_gram25_run0 := by decide +kernel

private theorem box17503_8_gram25_run : box17503_8_gram23_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_8_gram25_run0 :=
  box17503_8_gram25_run0_eq

private def box17503_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram25_run0 0 0 1 10 (71858036567557) false).map Grid.toRows)
private def box17503_8_gram25_left : Option (Grid 11) := box17503_8_gram25_leftRows.map Grid.ofRows
private theorem box17503_8_gram25_left_eq : splitChild? row17503Orientation.signs box17503_8_gram25_run0 0 0 1 10 (71858036567557) false = box17503_8_gram25_left := by decide +kernel

private def box17503_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram25_run0 0 0 1 10 (71858036567557) true).map Grid.toRows)
private def box17503_8_gram25_right : Option (Grid 11) := box17503_8_gram25_rightRows.map Grid.ofRows
private theorem box17503_8_gram25_right_eq : splitChild? row17503Orientation.signs box17503_8_gram25_run0 0 0 1 10 (71858036567557) true = box17503_8_gram25_right := by decide +kernel

private def box17503_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram25_left.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_8_gram26_run0 : Option (Grid 11) := box17503_8_gram26_run0Rows.map Grid.ofRows
private theorem box17503_8_gram26_run0_eq : (box17503_8_gram25_left.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_8_gram26_run0 := by decide +kernel

private theorem box17503_8_gram26_run : box17503_8_gram25_left.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_8_gram26_run0 :=
  box17503_8_gram26_run0_eq

def box17503_8_gram26 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_8_gram26_checked : box17503_8_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram26_run (by decide +kernel)

private def box17503_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram25_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_8_gram27_run0 : Option (Grid 11) := box17503_8_gram27_run0Rows.map Grid.ofRows
private theorem box17503_8_gram27_run0_eq : (box17503_8_gram25_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_8_gram27_run0 := by decide +kernel

private theorem box17503_8_gram27_run : box17503_8_gram25_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_8_gram27_run0 :=
  box17503_8_gram27_run0_eq

private def box17503_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram27_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram27_left : Option (Grid 11) := box17503_8_gram27_leftRows.map Grid.ofRows
private theorem box17503_8_gram27_left_eq : splitChild? row17503Orientation.signs box17503_8_gram27_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram27_left := by decide +kernel

private def box17503_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram27_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram27_right : Option (Grid 11) := box17503_8_gram27_rightRows.map Grid.ofRows
private theorem box17503_8_gram27_right_eq : splitChild? row17503Orientation.signs box17503_8_gram27_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram27_right := by decide +kernel

private def box17503_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram27_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_8_gram28_run0 : Option (Grid 11) := box17503_8_gram28_run0Rows.map Grid.ofRows
private theorem box17503_8_gram28_run0_eq : (box17503_8_gram27_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_8_gram28_run0 := by decide +kernel

private theorem box17503_8_gram28_run : box17503_8_gram27_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_8_gram28_run0 :=
  box17503_8_gram28_run0_eq

private def box17503_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram28_run0 0 0 1 8 (76413743285238) false).map Grid.toRows)
private def box17503_8_gram28_left : Option (Grid 11) := box17503_8_gram28_leftRows.map Grid.ofRows
private theorem box17503_8_gram28_left_eq : splitChild? row17503Orientation.signs box17503_8_gram28_run0 0 0 1 8 (76413743285238) false = box17503_8_gram28_left := by decide +kernel

private def box17503_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram28_run0 0 0 1 8 (76413743285238) true).map Grid.toRows)
private def box17503_8_gram28_right : Option (Grid 11) := box17503_8_gram28_rightRows.map Grid.ofRows
private theorem box17503_8_gram28_right_eq : splitChild? row17503Orientation.signs box17503_8_gram28_run0 0 0 1 8 (76413743285238) true = box17503_8_gram28_right := by decide +kernel

private def box17503_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram28_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_8_gram29_run0 : Option (Grid 11) := box17503_8_gram29_run0Rows.map Grid.ofRows
private theorem box17503_8_gram29_run0_eq : (box17503_8_gram28_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_8_gram29_run0 := by decide +kernel

private theorem box17503_8_gram29_run : box17503_8_gram28_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_8_gram29_run0 :=
  box17503_8_gram29_run0_eq

def box17503_8_gram29 : Tree 11 := .close 2 0x87a18731
private theorem box17503_8_gram29_checked : box17503_8_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram29_run (by decide +kernel)

private def box17503_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram28_right.bind (run row17503Orientation.signs 8 0x8052803182a0a25050a8a0877083817350a287a1a0818031))).map Grid.toRows)
private def box17503_8_gram30_run0 : Option (Grid 11) := box17503_8_gram30_run0Rows.map Grid.ofRows
private theorem box17503_8_gram30_run0_eq : (box17503_8_gram28_right.bind (run row17503Orientation.signs 8 0x8052803182a0a25050a8a0877083817350a287a1a0818031)) = box17503_8_gram30_run0 := by decide +kernel

private def box17503_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram30_run0.bind (run row17503Orientation.signs 4 0x8052803182a0a250))).map Grid.toRows)
private def box17503_8_gram30_run8 : Option (Grid 11) := box17503_8_gram30_run8Rows.map Grid.ofRows
private theorem box17503_8_gram30_run8_eq : (box17503_8_gram30_run0.bind (run row17503Orientation.signs 4 0x8052803182a0a250)) = box17503_8_gram30_run8 := by decide +kernel

private theorem box17503_8_gram30_run : box17503_8_gram28_right.bind (run row17503Orientation.signs 12 0x8052803182a0a25050a8a0877083817350a287a1a0818031) = box17503_8_gram30_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8052803182a0a25050a8a0877083817350a287a1a0818031 box17503_8_gram30_run0_eq (box17503_8_gram30_run8_eq)

def box17503_8_gram30 : Tree 11 := .close 12 0x8052803182a0a25050a8a0877083817350a287a1a0818031
private theorem box17503_8_gram30_checked : box17503_8_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram30_run (by decide +kernel)

def box17503_8_gram28 : Tree 11 := .split 2 0x82a5a285 1 8 (76413743285238) box17503_8_gram29 box17503_8_gram30
private theorem box17503_8_gram28_checked : box17503_8_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram28_run box17503_8_gram28_left_eq box17503_8_gram28_right_eq box17503_8_gram29_checked box17503_8_gram30_checked

private def box17503_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram27_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_8_gram31_run0 : Option (Grid 11) := box17503_8_gram31_run0Rows.map Grid.ofRows
private theorem box17503_8_gram31_run0_eq : (box17503_8_gram27_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_8_gram31_run0 := by decide +kernel

private theorem box17503_8_gram31_run : box17503_8_gram27_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_8_gram31_run0 :=
  box17503_8_gram31_run0_eq

def box17503_8_gram31 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_8_gram31_checked : box17503_8_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram31_run (by decide +kernel)

def box17503_8_gram27 : Tree 11 := .split 1 0xa041 8 10 (-122349429750259) box17503_8_gram28 box17503_8_gram31
private theorem box17503_8_gram27_checked : box17503_8_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram27_run box17503_8_gram27_left_eq box17503_8_gram27_right_eq box17503_8_gram28_checked box17503_8_gram31_checked

def box17503_8_gram25 : Tree 11 := .split 2 0x408184a1 1 10 (71858036567557) box17503_8_gram26 box17503_8_gram27
private theorem box17503_8_gram25_checked : box17503_8_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram25_run box17503_8_gram25_left_eq box17503_8_gram25_right_eq box17503_8_gram26_checked box17503_8_gram27_checked

def box17503_8_gram23 : Tree 11 := .split 0 0x0 1 8 (52639924681137) box17503_8_gram24 box17503_8_gram25
private theorem box17503_8_gram23_checked : box17503_8_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram23_run box17503_8_gram23_left_eq box17503_8_gram23_right_eq box17503_8_gram24_checked box17503_8_gram25_checked

def box17503_8_gram9 : Tree 11 := .split 0 0x0 8 10 (-147595126341609) box17503_8_gram10 box17503_8_gram23
private theorem box17503_8_gram9_checked : box17503_8_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram9_run box17503_8_gram9_left_eq box17503_8_gram9_right_eq box17503_8_gram10_checked box17503_8_gram23_checked

def box17503_8_gram3 : Tree 11 := .split 1 0x8731 1 10 (46612339976207) box17503_8_gram4 box17503_8_gram9
theorem box17503_8_gram3_checked : box17503_8_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram3_run box17503_8_gram3_left_eq box17503_8_gram3_right_eq box17503_8_gram4_checked box17503_8_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
