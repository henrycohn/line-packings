module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram629_run : box17503_1_gram628_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram628_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram628_left

private def box17503_1_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram628_left 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram629_left : Option (Grid 11) := box17503_1_gram629_leftRows.map Grid.ofRows
private theorem box17503_1_gram629_left_eq : splitChild? row17503Orientation.signs box17503_1_gram628_left 0 0 1 10 (117323378788146) false = box17503_1_gram629_left := by decide +kernel

private def box17503_1_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram628_left 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram629_right : Option (Grid 11) := box17503_1_gram629_rightRows.map Grid.ofRows
private theorem box17503_1_gram629_right_eq : splitChild? row17503Orientation.signs box17503_1_gram628_left 0 0 1 10 (117323378788146) true = box17503_1_gram629_right := by decide +kernel

private def box17503_1_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram629_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram630_run0 : Option (Grid 11) := box17503_1_gram630_run0Rows.map Grid.ofRows
private theorem box17503_1_gram630_run0_eq : (box17503_1_gram629_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram630_run0 := by decide +kernel

private theorem box17503_1_gram630_run : box17503_1_gram629_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram630_run0 :=
  box17503_1_gram630_run0_eq

private def box17503_1_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram630_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram630_left : Option (Grid 11) := box17503_1_gram630_leftRows.map Grid.ofRows
private theorem box17503_1_gram630_left_eq : splitChild? row17503Orientation.signs box17503_1_gram630_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram630_left := by decide +kernel

private def box17503_1_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram630_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram630_right : Option (Grid 11) := box17503_1_gram630_rightRows.map Grid.ofRows
private theorem box17503_1_gram630_right_eq : splitChild? row17503Orientation.signs box17503_1_gram630_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram630_right := by decide +kernel

private def box17503_1_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram630_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_1_gram631_run0 : Option (Grid 11) := box17503_1_gram631_run0Rows.map Grid.ofRows
private theorem box17503_1_gram631_run0_eq : (box17503_1_gram630_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_1_gram631_run0 := by decide +kernel

private theorem box17503_1_gram631_run : box17503_1_gram630_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_1_gram631_run0 :=
  box17503_1_gram631_run0_eq

private def box17503_1_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram631_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram631_left : Option (Grid 11) := box17503_1_gram631_leftRows.map Grid.ofRows
private theorem box17503_1_gram631_left_eq : splitChild? row17503Orientation.signs box17503_1_gram631_run0 0 0 1 8 (119903842321146) false = box17503_1_gram631_left := by decide +kernel

private def box17503_1_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram631_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram631_right : Option (Grid 11) := box17503_1_gram631_rightRows.map Grid.ofRows
private theorem box17503_1_gram631_right_eq : splitChild? row17503Orientation.signs box17503_1_gram631_run0 0 0 1 8 (119903842321146) true = box17503_1_gram631_right := by decide +kernel

private def box17503_1_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram631_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_1_gram632_run0 : Option (Grid 11) := box17503_1_gram632_run0Rows.map Grid.ofRows
private theorem box17503_1_gram632_run0_eq : (box17503_1_gram631_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_1_gram632_run0 := by decide +kernel

private theorem box17503_1_gram632_run : box17503_1_gram631_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_1_gram632_run0 :=
  box17503_1_gram632_run0_eq

def box17503_1_gram632 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_1_gram632_checked : box17503_1_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram631_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram632_run (by decide +kernel)

private def box17503_1_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram631_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081a25175a851a887a35183a083a3818031))).map Grid.toRows)
private def box17503_1_gram633_run0 : Option (Grid 11) := box17503_1_gram633_run0Rows.map Grid.ofRows
private theorem box17503_1_gram633_run0_eq : (box17503_1_gram631_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081a25175a851a887a35183a083a3818031)) = box17503_1_gram633_run0 := by decide +kernel

private def box17503_1_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram633_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081))).map Grid.toRows)
private def box17503_1_gram633_run8 : Option (Grid 11) := box17503_1_gram633_run8Rows.map Grid.ofRows
private theorem box17503_1_gram633_run8_eq : (box17503_1_gram633_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081)) = box17503_1_gram633_run8 := by decide +kernel

private def box17503_1_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram633_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a2857285a974))).map Grid.toRows)
private def box17503_1_gram633_run16 : Option (Grid 11) := box17503_1_gram633_run16Rows.map Grid.ofRows
private theorem box17503_1_gram633_run16_eq : (box17503_1_gram633_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a2857285a974)) = box17503_1_gram633_run16 := by decide +kernel

private theorem box17503_1_gram633_run : box17503_1_gram631_right.bind (run row17503Orientation.signs 22 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081a25175a851a887a35183a083a3818031) = box17503_1_gram633_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081a25175a851a887a35183a083a3818031 box17503_1_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081 box17503_1_gram633_run8_eq (box17503_1_gram633_run16_eq))

def box17503_1_gram633 : Tree 11 := .close 22 0xa21021a99276a2857285a97475a174a19781748182a0a08787a1a081a25175a851a887a35183a083a3818031
private theorem box17503_1_gram633_checked : box17503_1_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram631_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram633_run (by decide +kernel)

def box17503_1_gram631 : Tree 11 := .split 2 0x53a8a381 1 8 (119903842321146) box17503_1_gram632 box17503_1_gram633
private theorem box17503_1_gram631_checked : box17503_1_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram630_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram631_run box17503_1_gram631_left_eq box17503_1_gram631_right_eq box17503_1_gram632_checked box17503_1_gram633_checked

private def box17503_1_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram630_right.bind (run row17503Orientation.signs 5 0x40a153a8a08384a1a381))).map Grid.toRows)
private def box17503_1_gram634_run0 : Option (Grid 11) := box17503_1_gram634_run0Rows.map Grid.ofRows
private theorem box17503_1_gram634_run0_eq : (box17503_1_gram630_right.bind (run row17503Orientation.signs 5 0x40a153a8a08384a1a381)) = box17503_1_gram634_run0 := by decide +kernel

private theorem box17503_1_gram634_run : box17503_1_gram630_right.bind (run row17503Orientation.signs 5 0x40a153a8a08384a1a381) = box17503_1_gram634_run0 :=
  box17503_1_gram634_run0_eq

private def box17503_1_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram634_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram634_left : Option (Grid 11) := box17503_1_gram634_leftRows.map Grid.ofRows
private theorem box17503_1_gram634_left_eq : splitChild? row17503Orientation.signs box17503_1_gram634_run0 0 0 1 8 (119903842321146) false = box17503_1_gram634_left := by decide +kernel

private def box17503_1_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram634_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram634_right : Option (Grid 11) := box17503_1_gram634_rightRows.map Grid.ofRows
private theorem box17503_1_gram634_right_eq : splitChild? row17503Orientation.signs box17503_1_gram634_run0 0 0 1 8 (119903842321146) true = box17503_1_gram634_right := by decide +kernel

private def box17503_1_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram634_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_1_gram635_run0 : Option (Grid 11) := box17503_1_gram635_run0Rows.map Grid.ofRows
private theorem box17503_1_gram635_run0_eq : (box17503_1_gram634_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_1_gram635_run0 := by decide +kernel

private theorem box17503_1_gram635_run : box17503_1_gram634_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_1_gram635_run0 :=
  box17503_1_gram635_run0_eq

def box17503_1_gram635 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_1_gram635_checked : box17503_1_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram634_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram635_run (by decide +kernel)

private def box17503_1_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram634_right.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8918487a3518384a1a381a08140818031))).map Grid.toRows)
private def box17503_1_gram636_run0 : Option (Grid 11) := box17503_1_gram636_run0Rows.map Grid.ofRows
private theorem box17503_1_gram636_run0_eq : (box17503_1_gram634_right.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8918487a3518384a1a381a08140818031)) = box17503_1_gram636_run0 := by decide +kernel

private def box17503_1_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram636_run0.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8))).map Grid.toRows)
private def box17503_1_gram636_run8 : Option (Grid 11) := box17503_1_gram636_run8Rows.map Grid.ofRows
private theorem box17503_1_gram636_run8_eq : (box17503_1_gram636_run0.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8)) = box17503_1_gram636_run8 := by decide +kernel

private def box17503_1_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram636_run8.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a1))).map Grid.toRows)
private def box17503_1_gram636_run16 : Option (Grid 11) := box17503_1_gram636_run16Rows.map Grid.ofRows
private theorem box17503_1_gram636_run16_eq : (box17503_1_gram636_run8.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a1)) = box17503_1_gram636_run16 := by decide +kernel

private def box17503_1_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram636_run16.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974))).map Grid.toRows)
private def box17503_1_gram636_run24 : Option (Grid 11) := box17503_1_gram636_run24Rows.map Grid.ofRows
private theorem box17503_1_gram636_run24_eq : (box17503_1_gram636_run16.bind (run row17503Orientation.signs 8 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974)) = box17503_1_gram636_run24 := by decide +kernel

private def box17503_1_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram636_run24.bind (run row17503Orientation.signs 7 0x976292a1a9819781a25172518731))).map Grid.toRows)
private def box17503_1_gram636_run32 : Option (Grid 11) := box17503_1_gram636_run32Rows.map Grid.ofRows
private theorem box17503_1_gram636_run32_eq : (box17503_1_gram636_run24.bind (run row17503Orientation.signs 7 0x976292a1a9819781a25172518731)) = box17503_1_gram636_run32 := by decide +kernel

private theorem box17503_1_gram636_run : box17503_1_gram634_right.bind (run row17503Orientation.signs 39 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8918487a3518384a1a381a08140818031) = box17503_1_gram636_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8918487a3518384a1a381a08140818031 box17503_1_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8 box17503_1_gram636_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a1 box17503_1_gram636_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974 box17503_1_gram636_run24_eq (box17503_1_gram636_run32_eq))))

def box17503_1_gram636 : Tree 11 := .close 39 0x976292a1a9819781a2517251873121a0a1875187a087927672859184a974978391837183817387a175a174a182a174819381a251873184a075a871a851a8918487a3518384a1a381a08140818031
private theorem box17503_1_gram636_checked : box17503_1_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram634_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram636_run (by decide +kernel)

def box17503_1_gram634 : Tree 11 := .split 5 0x40a153a8a08384a1a381 1 8 (119903842321146) box17503_1_gram635 box17503_1_gram636
private theorem box17503_1_gram634_checked : box17503_1_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram630_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram634_run box17503_1_gram634_left_eq box17503_1_gram634_right_eq box17503_1_gram635_checked box17503_1_gram636_checked

def box17503_1_gram630 : Tree 11 := .split 1 0xa371 8 10 (-65487321938682) box17503_1_gram631 box17503_1_gram634
private theorem box17503_1_gram630_checked : box17503_1_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram629_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram630_run box17503_1_gram630_left_eq box17503_1_gram630_right_eq box17503_1_gram631_checked box17503_1_gram634_checked

private def box17503_1_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram629_right.bind (run row17503Orientation.signs 3 0x51a4a371a041))).map Grid.toRows)
private def box17503_1_gram637_run0 : Option (Grid 11) := box17503_1_gram637_run0Rows.map Grid.ofRows
private theorem box17503_1_gram637_run0_eq : (box17503_1_gram629_right.bind (run row17503Orientation.signs 3 0x51a4a371a041)) = box17503_1_gram637_run0 := by decide +kernel

private theorem box17503_1_gram637_run : box17503_1_gram629_right.bind (run row17503Orientation.signs 3 0x51a4a371a041) = box17503_1_gram637_run0 :=
  box17503_1_gram637_run0_eq

private def box17503_1_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram637_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram637_left : Option (Grid 11) := box17503_1_gram637_leftRows.map Grid.ofRows
private theorem box17503_1_gram637_left_eq : splitChild? row17503Orientation.signs box17503_1_gram637_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram637_left := by decide +kernel

private def box17503_1_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram637_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram637_right : Option (Grid 11) := box17503_1_gram637_rightRows.map Grid.ofRows
private theorem box17503_1_gram637_right_eq : splitChild? row17503Orientation.signs box17503_1_gram637_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram637_right := by decide +kernel

private theorem box17503_1_gram638_run : box17503_1_gram637_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram637_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram637_left

private def box17503_1_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram637_left 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram638_left : Option (Grid 11) := box17503_1_gram638_leftRows.map Grid.ofRows
private theorem box17503_1_gram638_left_eq : splitChild? row17503Orientation.signs box17503_1_gram637_left 0 0 1 8 (119903842321146) false = box17503_1_gram638_left := by decide +kernel

private def box17503_1_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram637_left 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram638_right : Option (Grid 11) := box17503_1_gram638_rightRows.map Grid.ofRows
private theorem box17503_1_gram638_right_eq : splitChild? row17503Orientation.signs box17503_1_gram637_left 0 0 1 8 (119903842321146) true = box17503_1_gram638_right := by decide +kernel

private def box17503_1_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram638_left.bind (run row17503Orientation.signs 6 0x4081904184a0a08140818031))).map Grid.toRows)
private def box17503_1_gram639_run0 : Option (Grid 11) := box17503_1_gram639_run0Rows.map Grid.ofRows
private theorem box17503_1_gram639_run0_eq : (box17503_1_gram638_left.bind (run row17503Orientation.signs 6 0x4081904184a0a08140818031)) = box17503_1_gram639_run0 := by decide +kernel

private theorem box17503_1_gram639_run : box17503_1_gram638_left.bind (run row17503Orientation.signs 6 0x4081904184a0a08140818031) = box17503_1_gram639_run0 :=
  box17503_1_gram639_run0_eq

private def box17503_1_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram639_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram639_left : Option (Grid 11) := box17503_1_gram639_leftRows.map Grid.ofRows
private theorem box17503_1_gram639_left_eq : splitChild? row17503Orientation.signs box17503_1_gram639_run0 0 0 1 10 (130282393000512) false = box17503_1_gram639_left := by decide +kernel

private def box17503_1_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram639_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram639_right : Option (Grid 11) := box17503_1_gram639_rightRows.map Grid.ofRows
private theorem box17503_1_gram639_right_eq : splitChild? row17503Orientation.signs box17503_1_gram639_run0 0 0 1 10 (130282393000512) true = box17503_1_gram639_right := by decide +kernel

private def box17503_1_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram639_left.bind (run row17503Orientation.signs 8 0x8094906260524081657175a850a861985187a0879184718387a1873184a087a3a381a081))).map Grid.toRows)
private def box17503_1_gram640_run0 : Option (Grid 11) := box17503_1_gram640_run0Rows.map Grid.ofRows
private theorem box17503_1_gram640_run0_eq : (box17503_1_gram639_left.bind (run row17503Orientation.signs 8 0x8094906260524081657175a850a861985187a0879184718387a1873184a087a3a381a081)) = box17503_1_gram640_run0 := by decide +kernel

private def box17503_1_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram640_run0.bind (run row17503Orientation.signs 8 0x8094906260524081657175a850a861985187a087))).map Grid.toRows)
private def box17503_1_gram640_run8 : Option (Grid 11) := box17503_1_gram640_run8Rows.map Grid.ofRows
private theorem box17503_1_gram640_run8_eq : (box17503_1_gram640_run0.bind (run row17503Orientation.signs 8 0x8094906260524081657175a850a861985187a087)) = box17503_1_gram640_run8 := by decide +kernel

private def box17503_1_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram640_run8.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_1_gram640_run16 : Option (Grid 11) := box17503_1_gram640_run16Rows.map Grid.ofRows
private theorem box17503_1_gram640_run16_eq : (box17503_1_gram640_run8.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_1_gram640_run16 := by decide +kernel

private theorem box17503_1_gram640_run : box17503_1_gram639_left.bind (run row17503Orientation.signs 18 0x8094906260524081657175a850a861985187a0879184718387a1873184a087a3a381a081) = box17503_1_gram640_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094906260524081657175a850a861985187a0879184718387a1873184a087a3a381a081 box17503_1_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906260524081657175a850a861985187a087 box17503_1_gram640_run8_eq (box17503_1_gram640_run16_eq))

def box17503_1_gram640 : Tree 11 := .close 18 0x8094906260524081657175a850a861985187a0879184718387a1873184a087a3a381a081
private theorem box17503_1_gram640_checked : box17503_1_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram639_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram640_run (by decide +kernel)

private def box17503_1_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram639_right.bind (run row17503Orientation.signs 8 0x80949062605265716198518740818671612075a8619891847183605287a184a050a887a3a381a041))).map Grid.toRows)
private def box17503_1_gram641_run0 : Option (Grid 11) := box17503_1_gram641_run0Rows.map Grid.ofRows
private theorem box17503_1_gram641_run0_eq : (box17503_1_gram639_right.bind (run row17503Orientation.signs 8 0x80949062605265716198518740818671612075a8619891847183605287a184a050a887a3a381a041)) = box17503_1_gram641_run0 := by decide +kernel

private def box17503_1_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram641_run0.bind (run row17503Orientation.signs 8 0x80949062605265716198518740818671612075a861989184))).map Grid.toRows)
private def box17503_1_gram641_run8 : Option (Grid 11) := box17503_1_gram641_run8Rows.map Grid.ofRows
private theorem box17503_1_gram641_run8_eq : (box17503_1_gram641_run0.bind (run row17503Orientation.signs 8 0x80949062605265716198518740818671612075a861989184)) = box17503_1_gram641_run8 := by decide +kernel

private def box17503_1_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram641_run8.bind (run row17503Orientation.signs 4 0x8094906260526571))).map Grid.toRows)
private def box17503_1_gram641_run16 : Option (Grid 11) := box17503_1_gram641_run16Rows.map Grid.ofRows
private theorem box17503_1_gram641_run16_eq : (box17503_1_gram641_run8.bind (run row17503Orientation.signs 4 0x8094906260526571)) = box17503_1_gram641_run16 := by decide +kernel

private theorem box17503_1_gram641_run : box17503_1_gram639_right.bind (run row17503Orientation.signs 20 0x80949062605265716198518740818671612075a8619891847183605287a184a050a887a3a381a041) = box17503_1_gram641_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80949062605265716198518740818671612075a8619891847183605287a184a050a887a3a381a041 box17503_1_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80949062605265716198518740818671612075a861989184 box17503_1_gram641_run8_eq (box17503_1_gram641_run16_eq))

def box17503_1_gram641 : Tree 11 := .close 20 0x80949062605265716198518740818671612075a8619891847183605287a184a050a887a3a381a041
private theorem box17503_1_gram641_checked : box17503_1_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram639_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram641_run (by decide +kernel)

def box17503_1_gram639 : Tree 11 := .split 6 0x4081904184a0a08140818031 1 10 (130282393000512) box17503_1_gram640 box17503_1_gram641
private theorem box17503_1_gram639_checked : box17503_1_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram638_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram639_run box17503_1_gram639_left_eq box17503_1_gram639_right_eq box17503_1_gram640_checked box17503_1_gram641_checked

private def box17503_1_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram638_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_1_gram642_run0 : Option (Grid 11) := box17503_1_gram642_run0Rows.map Grid.ofRows
private theorem box17503_1_gram642_run0_eq : (box17503_1_gram638_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_1_gram642_run0 := by decide +kernel

private theorem box17503_1_gram642_run : box17503_1_gram638_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_1_gram642_run0 :=
  box17503_1_gram642_run0_eq

private def box17503_1_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram642_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram642_left : Option (Grid 11) := box17503_1_gram642_leftRows.map Grid.ofRows
private theorem box17503_1_gram642_left_eq : splitChild? row17503Orientation.signs box17503_1_gram642_run0 0 0 1 10 (130282393000512) false = box17503_1_gram642_left := by decide +kernel

private def box17503_1_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram642_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram642_right : Option (Grid 11) := box17503_1_gram642_rightRows.map Grid.ofRows
private theorem box17503_1_gram642_right_eq : splitChild? row17503Orientation.signs box17503_1_gram642_run0 0 0 1 10 (130282393000512) true = box17503_1_gram642_right := by decide +kernel

private def box17503_1_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram642_left.bind (run row17503Orientation.signs 8 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a851a850a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram643_run0 : Option (Grid 11) := box17503_1_gram643_run0Rows.map Grid.ofRows
private theorem box17503_1_gram643_run0_eq : (box17503_1_gram642_left.bind (run row17503Orientation.signs 8 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a851a850a8918487a384a140a1a381a081)) = box17503_1_gram643_run0 := by decide +kernel

private def box17503_1_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram643_run0.bind (run row17503Orientation.signs 8 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a8))).map Grid.toRows)
private def box17503_1_gram643_run8 : Option (Grid 11) := box17503_1_gram643_run8Rows.map Grid.ofRows
private theorem box17503_1_gram643_run8_eq : (box17503_1_gram643_run0.bind (run row17503Orientation.signs 8 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a8)) = box17503_1_gram643_run8 := by decide +kernel

private def box17503_1_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram643_run8.bind (run row17503Orientation.signs 8 0x905292a1a9212130321021a99276a28572859084a97474a1978174819031))).map Grid.toRows)
private def box17503_1_gram643_run16 : Option (Grid 11) := box17503_1_gram643_run16Rows.map Grid.ofRows
private theorem box17503_1_gram643_run16_eq : (box17503_1_gram643_run8.bind (run row17503Orientation.signs 8 0x905292a1a9212130321021a99276a28572859084a97474a1978174819031)) = box17503_1_gram643_run16 := by decide +kernel

private def box17503_1_gram643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram643_run16.bind (run row17503Orientation.signs 7 0x905292a1a9212130321021a99276))).map Grid.toRows)
private def box17503_1_gram643_run24 : Option (Grid 11) := box17503_1_gram643_run24Rows.map Grid.ofRows
private theorem box17503_1_gram643_run24_eq : (box17503_1_gram643_run16.bind (run row17503Orientation.signs 7 0x905292a1a9212130321021a99276)) = box17503_1_gram643_run24 := by decide +kernel

private theorem box17503_1_gram643_run : box17503_1_gram642_left.bind (run row17503Orientation.signs 31 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a851a850a8918487a384a140a1a381a081) = box17503_1_gram643_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a851a850a8918487a384a140a1a381a081 box17503_1_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a8 box17503_1_gram643_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a9212130321021a99276a28572859084a97474a1978174819031 box17503_1_gram643_run16_eq (box17503_1_gram643_run24_eq)))

def box17503_1_gram643 : Tree 11 := .close 31 0x905292a1a9212130321021a99276a28572859084a97474a197817481903182a0918487a175a19381a25184a075a851a850a8918487a384a140a1a381a081
private theorem box17503_1_gram643_checked : box17503_1_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram643_run (by decide +kernel)

private def box17503_1_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram642_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041))).map Grid.toRows)
private def box17503_1_gram644_run0 : Option (Grid 11) := box17503_1_gram644_run0Rows.map Grid.ofRows
private theorem box17503_1_gram644_run0_eq : (box17503_1_gram642_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041)) = box17503_1_gram644_run0 := by decide +kernel

private theorem box17503_1_gram644_run : box17503_1_gram642_right.bind (run row17503Orientation.signs 4 0xa25151a851a4a041) = box17503_1_gram644_run0 :=
  box17503_1_gram644_run0_eq

private def box17503_1_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram644_run0 0 0 8 10 (-78446336151048) false).map Grid.toRows)
private def box17503_1_gram644_left : Option (Grid 11) := box17503_1_gram644_leftRows.map Grid.ofRows
private theorem box17503_1_gram644_left_eq : splitChild? row17503Orientation.signs box17503_1_gram644_run0 0 0 8 10 (-78446336151048) false = box17503_1_gram644_left := by decide +kernel

private def box17503_1_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram644_run0 0 0 8 10 (-78446336151048) true).map Grid.toRows)
private def box17503_1_gram644_right : Option (Grid 11) := box17503_1_gram644_rightRows.map Grid.ofRows
private theorem box17503_1_gram644_right_eq : splitChild? row17503Orientation.signs box17503_1_gram644_run0 0 0 8 10 (-78446336151048) true = box17503_1_gram644_right := by decide +kernel

private def box17503_1_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram644_left.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a25175a853a851a850a8918487a384a1a381))).map Grid.toRows)
private def box17503_1_gram645_run0 : Option (Grid 11) := box17503_1_gram645_run0Rows.map Grid.ofRows
private theorem box17503_1_gram645_run0_eq : (box17503_1_gram644_left.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a25175a853a851a850a8918487a384a1a381)) = box17503_1_gram645_run0 := by decide +kernel

private def box17503_1_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram645_run0.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a251))).map Grid.toRows)
private def box17503_1_gram645_run8 : Option (Grid 11) := box17503_1_gram645_run8Rows.map Grid.ofRows
private theorem box17503_1_gram645_run8_eq : (box17503_1_gram645_run0.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a251)) = box17503_1_gram645_run8 := by decide +kernel

private def box17503_1_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram645_run8.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a5))).map Grid.toRows)
private def box17503_1_gram645_run16 : Option (Grid 11) := box17503_1_gram645_run16Rows.map Grid.ofRows
private theorem box17503_1_gram645_run16_eq : (box17503_1_gram645_run8.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a5)) = box17503_1_gram645_run16 := by decide +kernel

private def box17503_1_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram645_run16.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a0))).map Grid.toRows)
private def box17503_1_gram645_run24 : Option (Grid 11) := box17503_1_gram645_run24Rows.map Grid.ofRows
private theorem box17503_1_gram645_run24_eq : (box17503_1_gram645_run16.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a0)) = box17503_1_gram645_run24 := by decide +kernel

private def box17503_1_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram645_run24.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1))).map Grid.toRows)
private def box17503_1_gram645_run32 : Option (Grid 11) := box17503_1_gram645_run32Rows.map Grid.ofRows
private theorem box17503_1_gram645_run32_eq : (box17503_1_gram645_run24.bind (run row17503Orientation.signs 8 0x907697a470a490849762605274a172a150a140a1)) = box17503_1_gram645_run32 := by decide +kernel

private def box17503_1_gram645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram645_run32.bind (run row17503Orientation.signs 2 0x907697a4))).map Grid.toRows)
private def box17503_1_gram645_run40 : Option (Grid 11) := box17503_1_gram645_run40Rows.map Grid.ofRows
private theorem box17503_1_gram645_run40_eq : (box17503_1_gram645_run32.bind (run row17503Orientation.signs 2 0x907697a4)) = box17503_1_gram645_run40 := by decide +kernel

private theorem box17503_1_gram645_run : box17503_1_gram644_left.bind (run row17503Orientation.signs 42 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a25175a853a851a850a8918487a384a1a381) = box17503_1_gram645_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a25175a853a851a850a8918487a384a1a381 box17503_1_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a251 box17503_1_gram645_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a5 box17503_1_gram645_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a0 box17503_1_gram645_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x907697a470a490849762605274a172a150a140a1 box17503_1_gram645_run32_eq (box17503_1_gram645_run40_eq)))))

def box17503_1_gram645 : Tree 11 := .close 42 0x907697a470a490849762605274a172a150a140a1a0418490a98040989052a285928582a021a070a8a28587a1903182a087a582a57453954375a154a1938143814081a25175a853a851a850a8918487a384a1a381
private theorem box17503_1_gram645_checked : box17503_1_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram644_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram645_run (by decide +kernel)

private def box17503_1_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram644_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a182a053a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram646_run0 : Option (Grid 11) := box17503_1_gram646_run0Rows.map Grid.ofRows
private theorem box17503_1_gram646_run0_eq : (box17503_1_gram644_right.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a182a053a851a8918487a384a1a381a081)) = box17503_1_gram646_run0 := by decide +kernel

private def box17503_1_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram646_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a1))).map Grid.toRows)
private def box17503_1_gram646_run8 : Option (Grid 11) := box17503_1_gram646_run8Rows.map Grid.ofRows
private theorem box17503_1_gram646_run8_eq : (box17503_1_gram646_run0.bind (run row17503Orientation.signs 8 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a1)) = box17503_1_gram646_run8 := by decide +kernel

private def box17503_1_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram646_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928595439781))).map Grid.toRows)
private def box17503_1_gram646_run16 : Option (Grid 11) := box17503_1_gram646_run16Rows.map Grid.ofRows
private theorem box17503_1_gram646_run16_eq : (box17503_1_gram646_run8.bind (run row17503Orientation.signs 8 0x21a7a28772969276a285928595439781)) = box17503_1_gram646_run16 := by decide +kernel

private theorem box17503_1_gram646_run : box17503_1_gram644_right.bind (run row17503Orientation.signs 24 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a182a053a851a8918487a384a1a381a081) = box17503_1_gram646_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a182a053a851a8918487a384a1a381a081 box17503_1_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a1 box17503_1_gram646_run8_eq (box17503_1_gram646_run16_eq))

def box17503_1_gram646 : Tree 11 := .close 24 0x21a7a28772969276a28592859543978193814381725182a075a8a28587a154a182a053a851a8918487a384a1a381a081
private theorem box17503_1_gram646_checked : box17503_1_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram644_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram646_run (by decide +kernel)

def box17503_1_gram644 : Tree 11 := .split 4 0xa25151a851a4a041 8 10 (-78446336151048) box17503_1_gram645 box17503_1_gram646
private theorem box17503_1_gram644_checked : box17503_1_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram642_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram644_run box17503_1_gram644_left_eq box17503_1_gram644_right_eq box17503_1_gram645_checked box17503_1_gram646_checked

def box17503_1_gram642 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (130282393000512) box17503_1_gram643 box17503_1_gram644
private theorem box17503_1_gram642_checked : box17503_1_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram638_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram642_run box17503_1_gram642_left_eq box17503_1_gram642_right_eq box17503_1_gram643_checked box17503_1_gram644_checked

def box17503_1_gram638 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram639 box17503_1_gram642
private theorem box17503_1_gram638_checked : box17503_1_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram637_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram638_run box17503_1_gram638_left_eq box17503_1_gram638_right_eq box17503_1_gram639_checked box17503_1_gram642_checked

private theorem box17503_1_gram647_run : box17503_1_gram637_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram637_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram637_right

private def box17503_1_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram637_right 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram647_left : Option (Grid 11) := box17503_1_gram647_leftRows.map Grid.ofRows
private theorem box17503_1_gram647_left_eq : splitChild? row17503Orientation.signs box17503_1_gram637_right 0 0 1 8 (119903842321146) false = box17503_1_gram647_left := by decide +kernel

private def box17503_1_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram637_right 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram647_right : Option (Grid 11) := box17503_1_gram647_rightRows.map Grid.ofRows
private theorem box17503_1_gram647_right_eq : splitChild? row17503Orientation.signs box17503_1_gram637_right 0 0 1 8 (119903842321146) true = box17503_1_gram647_right := by decide +kernel

private def box17503_1_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram647_left.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a0431091844381408184a050a840a1a0818031))).map Grid.toRows)
private def box17503_1_gram648_run0 : Option (Grid 11) := box17503_1_gram648_run0Rows.map Grid.ofRows
private theorem box17503_1_gram648_run0_eq : (box17503_1_gram647_left.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a0431091844381408184a050a840a1a0818031)) = box17503_1_gram648_run0 := by decide +kernel

private def box17503_1_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram648_run0.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a04310))).map Grid.toRows)
private def box17503_1_gram648_run8 : Option (Grid 11) := box17503_1_gram648_run8Rows.map Grid.ofRows
private theorem box17503_1_gram648_run8_eq : (box17503_1_gram648_run0.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a04310)) = box17503_1_gram648_run8 := by decide +kernel

private def box17503_1_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram648_run8.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031))).map Grid.toRows)
private def box17503_1_gram648_run16 : Option (Grid 11) := box17503_1_gram648_run16Rows.map Grid.ofRows
private theorem box17503_1_gram648_run16_eq : (box17503_1_gram648_run8.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031)) = box17503_1_gram648_run16 := by decide +kernel

private def box17503_1_gram648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram648_run16.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0))).map Grid.toRows)
private def box17503_1_gram648_run24 : Option (Grid 11) := box17503_1_gram648_run24Rows.map Grid.ofRows
private theorem box17503_1_gram648_run24_eq : (box17503_1_gram648_run16.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0)) = box17503_1_gram648_run24 := by decide +kernel

private def box17503_1_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram648_run24.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a8))).map Grid.toRows)
private def box17503_1_gram648_run32 : Option (Grid 11) := box17503_1_gram648_run32Rows.map Grid.ofRows
private theorem box17503_1_gram648_run32_eq : (box17503_1_gram648_run24.bind (run row17503Orientation.signs 8 0x809490529271403184a09580729697a474a17430431070a8)) = box17503_1_gram648_run32 := by decide +kernel

private def box17503_1_gram648_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram648_run32.bind (run row17503Orientation.signs 4 0x8094905292714031))).map Grid.toRows)
private def box17503_1_gram648_run40 : Option (Grid 11) := box17503_1_gram648_run40Rows.map Grid.ofRows
private theorem box17503_1_gram648_run40_eq : (box17503_1_gram648_run32.bind (run row17503Orientation.signs 4 0x8094905292714031)) = box17503_1_gram648_run40 := by decide +kernel

private theorem box17503_1_gram648_run : box17503_1_gram647_left.bind (run row17503Orientation.signs 44 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a0431091844381408184a050a840a1a0818031) = box17503_1_gram648_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a0431091844381408184a050a840a1a0818031 box17503_1_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a04310 box17503_1_gram648_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031 box17503_1_gram648_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0 box17503_1_gram648_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529271403184a09580729697a474a17430431070a8 box17503_1_gram648_run32_eq (box17503_1_gram648_run40_eq)))))

def box17503_1_gram648 : Tree 11 := .close 44 0x809490529271403184a09580729697a474a17430431070a89184908487a34381a3419231403184a0a98193814381403184a0431091849031403184a0431093814381403184a0431091844381408184a050a840a1a0818031
private theorem box17503_1_gram648_checked : box17503_1_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram647_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram648_run (by decide +kernel)

private def box17503_1_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram647_right.bind (run row17503Orientation.signs 8 0x903151a85183938153a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram649_run0 : Option (Grid 11) := box17503_1_gram649_run0Rows.map Grid.ofRows
private theorem box17503_1_gram649_run0_eq : (box17503_1_gram647_right.bind (run row17503Orientation.signs 8 0x903151a85183938153a8918484a1a381a0818031)) = box17503_1_gram649_run0 := by decide +kernel

private def box17503_1_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram649_run0.bind (run row17503Orientation.signs 2 0x903151a8))).map Grid.toRows)
private def box17503_1_gram649_run8 : Option (Grid 11) := box17503_1_gram649_run8Rows.map Grid.ofRows
private theorem box17503_1_gram649_run8_eq : (box17503_1_gram649_run0.bind (run row17503Orientation.signs 2 0x903151a8)) = box17503_1_gram649_run8 := by decide +kernel

private theorem box17503_1_gram649_run : box17503_1_gram647_right.bind (run row17503Orientation.signs 10 0x903151a85183938153a8918484a1a381a0818031) = box17503_1_gram649_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x903151a85183938153a8918484a1a381a0818031 box17503_1_gram649_run0_eq (box17503_1_gram649_run8_eq)

private def box17503_1_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram649_run8 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram649_left : Option (Grid 11) := box17503_1_gram649_leftRows.map Grid.ofRows
private theorem box17503_1_gram649_left_eq : splitChild? row17503Orientation.signs box17503_1_gram649_run8 0 0 1 10 (130282393000512) false = box17503_1_gram649_left := by decide +kernel

private def box17503_1_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram649_run8 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram649_right : Option (Grid 11) := box17503_1_gram649_rightRows.map Grid.ofRows
private theorem box17503_1_gram649_right_eq : splitChild? row17503Orientation.signs box17503_1_gram649_run8 0 0 1 10 (130282393000512) true = box17503_1_gram649_right := by decide +kernel

private def box17503_1_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram649_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a850a8918487a384a140a1a381a081a251))).map Grid.toRows)
private def box17503_1_gram650_run0 : Option (Grid 11) := box17503_1_gram650_run0Rows.map Grid.ofRows
private theorem box17503_1_gram650_run0_eq : (box17503_1_gram649_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a850a8918487a384a140a1a381a081a251)) = box17503_1_gram650_run0 := by decide +kernel

private def box17503_1_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram650_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a8))).map Grid.toRows)
private def box17503_1_gram650_run8 : Option (Grid 11) := box17503_1_gram650_run8Rows.map Grid.ofRows
private theorem box17503_1_gram650_run8_eq : (box17503_1_gram650_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a8)) = box17503_1_gram650_run8 := by decide +kernel

private def box17503_1_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram650_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0a980a0879276a28572859184))).map Grid.toRows)
private def box17503_1_gram650_run16 : Option (Grid 11) := box17503_1_gram650_run16Rows.map Grid.ofRows
private theorem box17503_1_gram650_run16_eq : (box17503_1_gram650_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0a980a0879276a28572859184)) = box17503_1_gram650_run16 := by decide +kernel

private def box17503_1_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram650_run16.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_1_gram650_run24 : Option (Grid 11) := box17503_1_gram650_run24Rows.map Grid.ofRows
private theorem box17503_1_gram650_run24_eq : (box17503_1_gram650_run16.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_1_gram650_run24 := by decide +kernel

private theorem box17503_1_gram650_run : box17503_1_gram649_left.bind (run row17503Orientation.signs 27 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a850a8918487a384a140a1a381a081a251) = box17503_1_gram650_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a850a8918487a384a140a1a381a081a251 box17503_1_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a8 box17503_1_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a92121a0a980a0879276a28572859184 box17503_1_gram650_run16_eq (box17503_1_gram650_run24_eq)))

def box17503_1_gram650 : Tree 11 := .close 27 0x905295a192a1a92121a0a980a0879276a285728591849084978387a175a1938184a082a075a850a8918487a384a140a1a381a081a251
private theorem box17503_1_gram650_checked : box17503_1_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram650_run (by decide +kernel)

private def box17503_1_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram649_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a853a851a887a340a1a381a371a251a041))).map Grid.toRows)
private def box17503_1_gram651_run0 : Option (Grid 11) := box17503_1_gram651_run0Rows.map Grid.ofRows
private theorem box17503_1_gram651_run0_eq : (box17503_1_gram649_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a853a851a887a340a1a381a371a251a041)) = box17503_1_gram651_run0 := by decide +kernel

private def box17503_1_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram651_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a8))).map Grid.toRows)
private def box17503_1_gram651_run8 : Option (Grid 11) := box17503_1_gram651_run8Rows.map Grid.ofRows
private theorem box17503_1_gram651_run8_eq : (box17503_1_gram651_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a8)) = box17503_1_gram651_run8 := by decide +kernel

private def box17503_1_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram651_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285))).map Grid.toRows)
private def box17503_1_gram651_run16 : Option (Grid 11) := box17503_1_gram651_run16Rows.map Grid.ofRows
private theorem box17503_1_gram651_run16_eq : (box17503_1_gram651_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285)) = box17503_1_gram651_run16 := by decide +kernel

private def box17503_1_gram651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram651_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4))).map Grid.toRows)
private def box17503_1_gram651_run24 : Option (Grid 11) := box17503_1_gram651_run24Rows.map Grid.ofRows
private theorem box17503_1_gram651_run24_eq : (box17503_1_gram651_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285728571a4)) = box17503_1_gram651_run24 := by decide +kernel

private theorem box17503_1_gram651_run : box17503_1_gram649_right.bind (run row17503Orientation.signs 32 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a853a851a887a340a1a381a371a251a041) = box17503_1_gram651_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a853a851a887a340a1a381a371a251a041 box17503_1_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a8 box17503_1_gram651_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285 box17503_1_gram651_run16_eq (box17503_1_gram651_run24_eq)))

def box17503_1_gram651 : Tree 11 := .close 32 0x21a7219772969276a2859285728571a4954374a197817481938182a021a0a285918487a175a154a1438184a082a075a853a851a887a340a1a381a371a251a041
private theorem box17503_1_gram651_checked : box17503_1_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram649_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram651_run (by decide +kernel)

def box17503_1_gram649 : Tree 11 := .split 10 0x903151a85183938153a8918484a1a381a0818031 1 10 (130282393000512) box17503_1_gram650 box17503_1_gram651
private theorem box17503_1_gram649_checked : box17503_1_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram647_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram649_run box17503_1_gram649_left_eq box17503_1_gram649_right_eq box17503_1_gram650_checked box17503_1_gram651_checked

def box17503_1_gram647 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram648 box17503_1_gram649
private theorem box17503_1_gram647_checked : box17503_1_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram637_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram647_run box17503_1_gram647_left_eq box17503_1_gram647_right_eq box17503_1_gram648_checked box17503_1_gram649_checked

def box17503_1_gram637 : Tree 11 := .split 3 0x51a4a371a041 8 10 (-65487321938682) box17503_1_gram638 box17503_1_gram647
private theorem box17503_1_gram637_checked : box17503_1_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram629_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram637_run box17503_1_gram637_left_eq box17503_1_gram637_right_eq box17503_1_gram638_checked box17503_1_gram647_checked

def box17503_1_gram629 : Tree 11 := .split 0 0x0 1 10 (117323378788146) box17503_1_gram630 box17503_1_gram637
theorem box17503_1_gram629_checked : box17503_1_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram628_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram629_run box17503_1_gram629_left_eq box17503_1_gram629_right_eq box17503_1_gram630_checked box17503_1_gram637_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
