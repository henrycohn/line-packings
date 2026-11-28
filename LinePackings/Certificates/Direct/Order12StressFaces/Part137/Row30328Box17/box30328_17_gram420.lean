module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram348_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_17_gram420_run0 : Option (Grid 12) := box30328_17_gram420_run0Rows.map Grid.ofRows
private theorem box30328_17_gram420_run0_eq : (box30328_17_gram348_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_17_gram420_run0 := by decide +kernel

private theorem box30328_17_gram420_run : box30328_17_gram348_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_17_gram420_run0 :=
  box30328_17_gram420_run0_eq

private def box30328_17_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram420_run0 0 0 0 5 (161028099272603) false).map Grid.toRows)
private def box30328_17_gram420_left : Option (Grid 12) := box30328_17_gram420_leftRows.map Grid.ofRows
private theorem box30328_17_gram420_left_eq : splitChild? row30328Orientation.signs box30328_17_gram420_run0 0 0 0 5 (161028099272603) false = box30328_17_gram420_left := by decide +kernel

private def box30328_17_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram420_run0 0 0 0 5 (161028099272603) true).map Grid.toRows)
private def box30328_17_gram420_right : Option (Grid 12) := box30328_17_gram420_rightRows.map Grid.ofRows
private theorem box30328_17_gram420_right_eq : splitChild? row30328Orientation.signs box30328_17_gram420_run0 0 0 0 5 (161028099272603) true = box30328_17_gram420_right := by decide +kernel

private theorem box30328_17_gram421_run : box30328_17_gram420_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram420_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram420_left

private def box30328_17_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram420_left 0 0 0 7 (161028099272603) false).map Grid.toRows)
private def box30328_17_gram421_left : Option (Grid 12) := box30328_17_gram421_leftRows.map Grid.ofRows
private theorem box30328_17_gram421_left_eq : splitChild? row30328Orientation.signs box30328_17_gram420_left 0 0 0 7 (161028099272603) false = box30328_17_gram421_left := by decide +kernel

private def box30328_17_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram420_left 0 0 0 7 (161028099272603) true).map Grid.toRows)
private def box30328_17_gram421_right : Option (Grid 12) := box30328_17_gram421_rightRows.map Grid.ofRows
private theorem box30328_17_gram421_right_eq : splitChild? row30328Orientation.signs box30328_17_gram420_left 0 0 0 7 (161028099272603) true = box30328_17_gram421_right := by decide +kernel

private theorem box30328_17_gram422_run : box30328_17_gram421_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram421_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram421_left

private def box30328_17_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram421_left 0 0 5 7 (-81796091322116) false).map Grid.toRows)
private def box30328_17_gram422_left : Option (Grid 12) := box30328_17_gram422_leftRows.map Grid.ofRows
private theorem box30328_17_gram422_left_eq : splitChild? row30328Orientation.signs box30328_17_gram421_left 0 0 5 7 (-81796091322116) false = box30328_17_gram422_left := by decide +kernel

private def box30328_17_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram421_left 0 0 5 7 (-81796091322116) true).map Grid.toRows)
private def box30328_17_gram422_right : Option (Grid 12) := box30328_17_gram422_rightRows.map Grid.ofRows
private theorem box30328_17_gram422_right_eq : splitChild? row30328Orientation.signs box30328_17_gram421_left 0 0 5 7 (-81796091322116) true = box30328_17_gram422_right := by decide +kernel

private def box30328_17_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram422_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_17_gram423_run0 : Option (Grid 12) := box30328_17_gram423_run0Rows.map Grid.ofRows
private theorem box30328_17_gram423_run0_eq : (box30328_17_gram422_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75)) = box30328_17_gram423_run0 := by decide +kernel

private theorem box30328_17_gram423_run : box30328_17_gram422_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75) = box30328_17_gram423_run0 :=
  box30328_17_gram423_run0_eq

private def box30328_17_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram423_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram423_left : Option (Grid 12) := box30328_17_gram423_leftRows.map Grid.ofRows
private theorem box30328_17_gram423_left_eq : splitChild? row30328Orientation.signs box30328_17_gram423_run0 0 0 0 5 (137985745758451) false = box30328_17_gram423_left := by decide +kernel

private def box30328_17_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram423_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram423_right : Option (Grid 12) := box30328_17_gram423_rightRows.map Grid.ofRows
private theorem box30328_17_gram423_right_eq : splitChild? row30328Orientation.signs box30328_17_gram423_run0 0 0 0 5 (137985745758451) true = box30328_17_gram423_right := by decide +kernel

private def box30328_17_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram423_left.bind (run row30328Orientation.signs 3 0x82b6b0528650))).map Grid.toRows)
private def box30328_17_gram424_run0 : Option (Grid 12) := box30328_17_gram424_run0Rows.map Grid.ofRows
private theorem box30328_17_gram424_run0_eq : (box30328_17_gram423_left.bind (run row30328Orientation.signs 3 0x82b6b0528650)) = box30328_17_gram424_run0 := by decide +kernel

private theorem box30328_17_gram424_run : box30328_17_gram423_left.bind (run row30328Orientation.signs 3 0x82b6b0528650) = box30328_17_gram424_run0 :=
  box30328_17_gram424_run0_eq

private def box30328_17_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram424_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram424_left : Option (Grid 12) := box30328_17_gram424_leftRows.map Grid.ofRows
private theorem box30328_17_gram424_left_eq : splitChild? row30328Orientation.signs box30328_17_gram424_run0 0 0 0 7 (137985745758451) false = box30328_17_gram424_left := by decide +kernel

private def box30328_17_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram424_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram424_right : Option (Grid 12) := box30328_17_gram424_rightRows.map Grid.ofRows
private theorem box30328_17_gram424_right_eq : splitChild? row30328Orientation.signs box30328_17_gram424_run0 0 0 0 7 (137985745758451) true = box30328_17_gram424_right := by decide +kernel

private def box30328_17_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram424_left.bind (run row30328Orientation.signs 7 0xb873875087308052825082303270))).map Grid.toRows)
private def box30328_17_gram425_run0 : Option (Grid 12) := box30328_17_gram425_run0Rows.map Grid.ofRows
private theorem box30328_17_gram425_run0_eq : (box30328_17_gram424_left.bind (run row30328Orientation.signs 7 0xb873875087308052825082303270)) = box30328_17_gram425_run0 := by decide +kernel

private theorem box30328_17_gram425_run : box30328_17_gram424_left.bind (run row30328Orientation.signs 7 0xb873875087308052825082303270) = box30328_17_gram425_run0 :=
  box30328_17_gram425_run0_eq

def box30328_17_gram425 : Tree 12 := .close 7 0xb873875087308052825082303270
private theorem box30328_17_gram425_checked : box30328_17_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram424_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram425_run (by decide +kernel)

private def box30328_17_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram424_right.bind (run row30328Orientation.signs 22 0xb652658086508520652060b882b6b052805286b0865082508230b0a782b6b2a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_17_gram426_run0 : Option (Grid 12) := box30328_17_gram426_run0Rows.map Grid.ofRows
private theorem box30328_17_gram426_run0_eq : (box30328_17_gram424_right.bind (run row30328Orientation.signs 22 0xb652658086508520652060b882b6b052805286b0865082508230b0a782b6b2a6a0738073a672a07232707230)) = box30328_17_gram426_run0 := by decide +kernel

private theorem box30328_17_gram426_run : box30328_17_gram424_right.bind (run row30328Orientation.signs 22 0xb652658086508520652060b882b6b052805286b0865082508230b0a782b6b2a6a0738073a672a07232707230) = box30328_17_gram426_run0 :=
  box30328_17_gram426_run0_eq

def box30328_17_gram426 : Tree 12 := .close 22 0xb652658086508520652060b882b6b052805286b0865082508230b0a782b6b2a6a0738073a672a07232707230
private theorem box30328_17_gram426_checked : box30328_17_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram424_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram426_run (by decide +kernel)

def box30328_17_gram424 : Tree 12 := .split 3 0x82b6b0528650 0 7 (137985745758451) box30328_17_gram425 box30328_17_gram426
private theorem box30328_17_gram424_checked : box30328_17_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram423_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram424_run box30328_17_gram424_left_eq box30328_17_gram424_right_eq box30328_17_gram425_checked box30328_17_gram426_checked

private def box30328_17_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram423_right.bind (run row30328Orientation.signs 14 0x763063b8b38787308052821080528210805282b68650605281502150))).map Grid.toRows)
private def box30328_17_gram427_run0 : Option (Grid 12) := box30328_17_gram427_run0Rows.map Grid.ofRows
private theorem box30328_17_gram427_run0_eq : (box30328_17_gram423_right.bind (run row30328Orientation.signs 14 0x763063b8b38787308052821080528210805282b68650605281502150)) = box30328_17_gram427_run0 := by decide +kernel

private theorem box30328_17_gram427_run : box30328_17_gram423_right.bind (run row30328Orientation.signs 14 0x763063b8b38787308052821080528210805282b68650605281502150) = box30328_17_gram427_run0 :=
  box30328_17_gram427_run0_eq

def box30328_17_gram427 : Tree 12 := .close 14 0x763063b8b38787308052821080528210805282b68650605281502150
private theorem box30328_17_gram427_checked : box30328_17_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram423_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram427_run (by decide +kernel)

def box30328_17_gram423 : Tree 12 := .split 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75 0 5 (137985745758451) box30328_17_gram424 box30328_17_gram427
private theorem box30328_17_gram423_checked : box30328_17_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram422_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram423_run box30328_17_gram423_left_eq box30328_17_gram423_right_eq box30328_17_gram424_checked box30328_17_gram427_checked

private def box30328_17_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram422_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_17_gram428_run0 : Option (Grid 12) := box30328_17_gram428_run0Rows.map Grid.ofRows
private theorem box30328_17_gram428_run0_eq : (box30328_17_gram422_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_17_gram428_run0 := by decide +kernel

private theorem box30328_17_gram428_run : box30328_17_gram422_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_17_gram428_run0 :=
  box30328_17_gram428_run0_eq

def box30328_17_gram428 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_17_gram428_checked : box30328_17_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram422_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram428_run (by decide +kernel)

def box30328_17_gram422 : Tree 12 := .split 0 0x0 5 7 (-81796091322116) box30328_17_gram423 box30328_17_gram428
private theorem box30328_17_gram422_checked : box30328_17_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram422_run box30328_17_gram422_left_eq box30328_17_gram422_right_eq box30328_17_gram423_checked box30328_17_gram428_checked

private def box30328_17_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram421_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_17_gram429_run0 : Option (Grid 12) := box30328_17_gram429_run0Rows.map Grid.ofRows
private theorem box30328_17_gram429_run0_eq : (box30328_17_gram421_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230)) = box30328_17_gram429_run0 := by decide +kernel

private theorem box30328_17_gram429_run : box30328_17_gram421_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230) = box30328_17_gram429_run0 :=
  box30328_17_gram429_run0_eq

def box30328_17_gram429 : Tree 12 := .close 9 0xa27332707230a32032a7a073a37232707230
private theorem box30328_17_gram429_checked : box30328_17_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram421_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram429_run (by decide +kernel)

def box30328_17_gram421 : Tree 12 := .split 0 0x0 0 7 (161028099272603) box30328_17_gram422 box30328_17_gram429
private theorem box30328_17_gram421_checked : box30328_17_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram420_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram421_run box30328_17_gram421_left_eq box30328_17_gram421_right_eq box30328_17_gram422_checked box30328_17_gram429_checked

private def box30328_17_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram420_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_17_gram430_run0 : Option (Grid 12) := box30328_17_gram430_run0Rows.map Grid.ofRows
private theorem box30328_17_gram430_run0_eq : (box30328_17_gram420_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_17_gram430_run0 := by decide +kernel

private theorem box30328_17_gram430_run : box30328_17_gram420_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_17_gram430_run0 :=
  box30328_17_gram430_run0_eq

private def box30328_17_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram430_run0 0 0 0 7 (161028099272603) false).map Grid.toRows)
private def box30328_17_gram430_left : Option (Grid 12) := box30328_17_gram430_leftRows.map Grid.ofRows
private theorem box30328_17_gram430_left_eq : splitChild? row30328Orientation.signs box30328_17_gram430_run0 0 0 0 7 (161028099272603) false = box30328_17_gram430_left := by decide +kernel

private def box30328_17_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram430_run0 0 0 0 7 (161028099272603) true).map Grid.toRows)
private def box30328_17_gram430_right : Option (Grid 12) := box30328_17_gram430_rightRows.map Grid.ofRows
private theorem box30328_17_gram430_right_eq : splitChild? row30328Orientation.signs box30328_17_gram430_run0 0 0 0 7 (161028099272603) true = box30328_17_gram430_right := by decide +kernel

private theorem box30328_17_gram431_run : box30328_17_gram430_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram430_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram430_left

private def box30328_17_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram430_left 0 0 5 7 (-81796091322116) false).map Grid.toRows)
private def box30328_17_gram431_left : Option (Grid 12) := box30328_17_gram431_leftRows.map Grid.ofRows
private theorem box30328_17_gram431_left_eq : splitChild? row30328Orientation.signs box30328_17_gram430_left 0 0 5 7 (-81796091322116) false = box30328_17_gram431_left := by decide +kernel

private def box30328_17_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram430_left 0 0 5 7 (-81796091322116) true).map Grid.toRows)
private def box30328_17_gram431_right : Option (Grid 12) := box30328_17_gram431_rightRows.map Grid.ofRows
private theorem box30328_17_gram431_right_eq : splitChild? row30328Orientation.signs box30328_17_gram430_left 0 0 5 7 (-81796091322116) true = box30328_17_gram431_right := by decide +kernel

private def box30328_17_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram431_left.bind (run row30328Orientation.signs 9 0xb2a68073a8b7a6b765b7b3a787b5ba758675))).map Grid.toRows)
private def box30328_17_gram432_run0 : Option (Grid 12) := box30328_17_gram432_run0Rows.map Grid.ofRows
private theorem box30328_17_gram432_run0_eq : (box30328_17_gram431_left.bind (run row30328Orientation.signs 9 0xb2a68073a8b7a6b765b7b3a787b5ba758675)) = box30328_17_gram432_run0 := by decide +kernel

private theorem box30328_17_gram432_run : box30328_17_gram431_left.bind (run row30328Orientation.signs 9 0xb2a68073a8b7a6b765b7b3a787b5ba758675) = box30328_17_gram432_run0 :=
  box30328_17_gram432_run0_eq

private def box30328_17_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram432_run0 0 0 0 5 (184070452786755) false).map Grid.toRows)
private def box30328_17_gram432_left : Option (Grid 12) := box30328_17_gram432_leftRows.map Grid.ofRows
private theorem box30328_17_gram432_left_eq : splitChild? row30328Orientation.signs box30328_17_gram432_run0 0 0 0 5 (184070452786755) false = box30328_17_gram432_left := by decide +kernel

private def box30328_17_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram432_run0 0 0 0 5 (184070452786755) true).map Grid.toRows)
private def box30328_17_gram432_right : Option (Grid 12) := box30328_17_gram432_rightRows.map Grid.ofRows
private theorem box30328_17_gram432_right_eq : splitChild? row30328Orientation.signs box30328_17_gram432_run0 0 0 0 5 (184070452786755) true = box30328_17_gram432_right := by decide +kernel

private def box30328_17_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram432_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_17_gram433_run0 : Option (Grid 12) := box30328_17_gram433_run0Rows.map Grid.ofRows
private theorem box30328_17_gram433_run0_eq : (box30328_17_gram432_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_17_gram433_run0 := by decide +kernel

private theorem box30328_17_gram433_run : box30328_17_gram432_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_17_gram433_run0 :=
  box30328_17_gram433_run0_eq

private def box30328_17_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram433_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram433_left : Option (Grid 12) := box30328_17_gram433_leftRows.map Grid.ofRows
private theorem box30328_17_gram433_left_eq : splitChild? row30328Orientation.signs box30328_17_gram433_run0 0 0 0 7 (137985745758451) false = box30328_17_gram433_left := by decide +kernel

private def box30328_17_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram433_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram433_right : Option (Grid 12) := box30328_17_gram433_rightRows.map Grid.ofRows
private theorem box30328_17_gram433_right_eq : splitChild? row30328Orientation.signs box30328_17_gram433_run0 0 0 0 7 (137985745758451) true = box30328_17_gram433_right := by decide +kernel

private def box30328_17_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram433_left.bind (run row30328Orientation.signs 17 0x63b8b3878675876363708730763063b8b37680526370823082b6637272a086703270))).map Grid.toRows)
private def box30328_17_gram434_run0 : Option (Grid 12) := box30328_17_gram434_run0Rows.map Grid.ofRows
private theorem box30328_17_gram434_run0_eq : (box30328_17_gram433_left.bind (run row30328Orientation.signs 17 0x63b8b3878675876363708730763063b8b37680526370823082b6637272a086703270)) = box30328_17_gram434_run0 := by decide +kernel

private theorem box30328_17_gram434_run : box30328_17_gram433_left.bind (run row30328Orientation.signs 17 0x63b8b3878675876363708730763063b8b37680526370823082b6637272a086703270) = box30328_17_gram434_run0 :=
  box30328_17_gram434_run0_eq

def box30328_17_gram434 : Tree 12 := .close 17 0x63b8b3878675876363708730763063b8b37680526370823082b6637272a086703270
private theorem box30328_17_gram434_checked : box30328_17_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram433_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram434_run (by decide +kernel)

private def box30328_17_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram433_right.bind (run row30328Orientation.signs 15 0x763063b8b3768652605265a063708250823082b6a0738073637232707230))).map Grid.toRows)
private def box30328_17_gram435_run0 : Option (Grid 12) := box30328_17_gram435_run0Rows.map Grid.ofRows
private theorem box30328_17_gram435_run0_eq : (box30328_17_gram433_right.bind (run row30328Orientation.signs 15 0x763063b8b3768652605265a063708250823082b6a0738073637232707230)) = box30328_17_gram435_run0 := by decide +kernel

private theorem box30328_17_gram435_run : box30328_17_gram433_right.bind (run row30328Orientation.signs 15 0x763063b8b3768652605265a063708250823082b6a0738073637232707230) = box30328_17_gram435_run0 :=
  box30328_17_gram435_run0_eq

def box30328_17_gram435 : Tree 12 := .close 15 0x763063b8b3768652605265a063708250823082b6a0738073637232707230
private theorem box30328_17_gram435_checked : box30328_17_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram433_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram435_run (by decide +kernel)

def box30328_17_gram433 : Tree 12 := .split 1 0x6052 0 7 (137985745758451) box30328_17_gram434 box30328_17_gram435
private theorem box30328_17_gram433_checked : box30328_17_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram432_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram433_run box30328_17_gram433_left_eq box30328_17_gram433_right_eq box30328_17_gram434_checked box30328_17_gram435_checked

private def box30328_17_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram432_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_17_gram436_run0 : Option (Grid 12) := box30328_17_gram436_run0Rows.map Grid.ofRows
private theorem box30328_17_gram436_run0_eq : (box30328_17_gram432_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_17_gram436_run0 := by decide +kernel

private theorem box30328_17_gram436_run : box30328_17_gram432_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_17_gram436_run0 :=
  box30328_17_gram436_run0_eq

private def box30328_17_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram436_run0 0 0 0 7 (137985745758451) false).map Grid.toRows)
private def box30328_17_gram436_left : Option (Grid 12) := box30328_17_gram436_leftRows.map Grid.ofRows
private theorem box30328_17_gram436_left_eq : splitChild? row30328Orientation.signs box30328_17_gram436_run0 0 0 0 7 (137985745758451) false = box30328_17_gram436_left := by decide +kernel

private def box30328_17_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram436_run0 0 0 0 7 (137985745758451) true).map Grid.toRows)
private def box30328_17_gram436_right : Option (Grid 12) := box30328_17_gram436_rightRows.map Grid.ofRows
private theorem box30328_17_gram436_right_eq : splitChild? row30328Orientation.signs box30328_17_gram436_run0 0 0 0 7 (137985745758451) true = box30328_17_gram436_right := by decide +kernel

private def box30328_17_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram436_left.bind (run row30328Orientation.signs 13 0x60526520607363b8b3766052867063706572637272a032a0a370))).map Grid.toRows)
private def box30328_17_gram437_run0 : Option (Grid 12) := box30328_17_gram437_run0Rows.map Grid.ofRows
private theorem box30328_17_gram437_run0_eq : (box30328_17_gram436_left.bind (run row30328Orientation.signs 13 0x60526520607363b8b3766052867063706572637272a032a0a370)) = box30328_17_gram437_run0 := by decide +kernel

private theorem box30328_17_gram437_run : box30328_17_gram436_left.bind (run row30328Orientation.signs 13 0x60526520607363b8b3766052867063706572637272a032a0a370) = box30328_17_gram437_run0 :=
  box30328_17_gram437_run0_eq

def box30328_17_gram437 : Tree 12 := .close 13 0x60526520607363b8b3766052867063706572637272a032a0a370
private theorem box30328_17_gram437_checked : box30328_17_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram436_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram437_run (by decide +kernel)

private def box30328_17_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram436_right.bind (run row30328Orientation.signs 22 0x80b6b076b0a560858675807387628652605265a082a072a0a860a8508730823082b6a0738073a67232707230))).map Grid.toRows)
private def box30328_17_gram438_run0 : Option (Grid 12) := box30328_17_gram438_run0Rows.map Grid.ofRows
private theorem box30328_17_gram438_run0_eq : (box30328_17_gram436_right.bind (run row30328Orientation.signs 22 0x80b6b076b0a560858675807387628652605265a082a072a0a860a8508730823082b6a0738073a67232707230)) = box30328_17_gram438_run0 := by decide +kernel

private theorem box30328_17_gram438_run : box30328_17_gram436_right.bind (run row30328Orientation.signs 22 0x80b6b076b0a560858675807387628652605265a082a072a0a860a8508730823082b6a0738073a67232707230) = box30328_17_gram438_run0 :=
  box30328_17_gram438_run0_eq

def box30328_17_gram438 : Tree 12 := .close 22 0x80b6b076b0a560858675807387628652605265a082a072a0a860a8508730823082b6a0738073a67232707230
private theorem box30328_17_gram438_checked : box30328_17_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram436_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram438_run (by decide +kernel)

def box30328_17_gram436 : Tree 12 := .split 2 0xa0526052 0 7 (137985745758451) box30328_17_gram437 box30328_17_gram438
private theorem box30328_17_gram436_checked : box30328_17_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram432_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram436_run box30328_17_gram436_left_eq box30328_17_gram436_right_eq box30328_17_gram437_checked box30328_17_gram438_checked

def box30328_17_gram432 : Tree 12 := .split 9 0xb2a68073a8b7a6b765b7b3a787b5ba758675 0 5 (184070452786755) box30328_17_gram433 box30328_17_gram436
private theorem box30328_17_gram432_checked : box30328_17_gram432.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram431_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram432_run box30328_17_gram432_left_eq box30328_17_gram432_right_eq box30328_17_gram433_checked box30328_17_gram436_checked

private def box30328_17_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram431_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_17_gram439_run0 : Option (Grid 12) := box30328_17_gram439_run0Rows.map Grid.ofRows
private theorem box30328_17_gram439_run0_eq : (box30328_17_gram431_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_17_gram439_run0 := by decide +kernel

private theorem box30328_17_gram439_run : box30328_17_gram431_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_17_gram439_run0 :=
  box30328_17_gram439_run0_eq

def box30328_17_gram439 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_17_gram439_checked : box30328_17_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram431_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram439_run (by decide +kernel)

def box30328_17_gram431 : Tree 12 := .split 0 0x0 5 7 (-81796091322116) box30328_17_gram432 box30328_17_gram439
private theorem box30328_17_gram431_checked : box30328_17_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram430_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram431_run box30328_17_gram431_left_eq box30328_17_gram431_right_eq box30328_17_gram432_checked box30328_17_gram439_checked

private def box30328_17_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram430_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_17_gram440_run0 : Option (Grid 12) := box30328_17_gram440_run0Rows.map Grid.ofRows
private theorem box30328_17_gram440_run0_eq : (box30328_17_gram430_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230)) = box30328_17_gram440_run0 := by decide +kernel

private theorem box30328_17_gram440_run : box30328_17_gram430_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230) = box30328_17_gram440_run0 :=
  box30328_17_gram440_run0_eq

def box30328_17_gram440 : Tree 12 := .close 7 0xa073a32032a7a073a37232707230
private theorem box30328_17_gram440_checked : box30328_17_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram430_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram440_run (by decide +kernel)

def box30328_17_gram430 : Tree 12 := .split 1 0xa052 0 7 (161028099272603) box30328_17_gram431 box30328_17_gram440
private theorem box30328_17_gram430_checked : box30328_17_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram420_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram430_run box30328_17_gram430_left_eq box30328_17_gram430_right_eq box30328_17_gram431_checked box30328_17_gram440_checked

def box30328_17_gram420 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (161028099272603) box30328_17_gram421 box30328_17_gram430
theorem box30328_17_gram420_checked : box30328_17_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram348_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram420_run box30328_17_gram420_left_eq box30328_17_gram420_right_eq box30328_17_gram421_checked box30328_17_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
