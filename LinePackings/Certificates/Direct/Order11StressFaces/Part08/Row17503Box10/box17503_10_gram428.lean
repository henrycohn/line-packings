module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram427_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_10_gram428_run0 : Option (Grid 11) := box17503_10_gram428_run0Rows.map Grid.ofRows
private theorem box17503_10_gram428_run0_eq : (box17503_10_gram427_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_10_gram428_run0 := by decide +kernel

private theorem box17503_10_gram428_run : box17503_10_gram427_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_10_gram428_run0 :=
  box17503_10_gram428_run0_eq

private def box17503_10_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram428_run0 0 0 8 10 (-48642364048421) false).map Grid.toRows)
private def box17503_10_gram428_left : Option (Grid 11) := box17503_10_gram428_leftRows.map Grid.ofRows
private theorem box17503_10_gram428_left_eq : splitChild? row17503Orientation.signs box17503_10_gram428_run0 0 0 8 10 (-48642364048421) false = box17503_10_gram428_left := by decide +kernel

private def box17503_10_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram428_run0 0 0 8 10 (-48642364048421) true).map Grid.toRows)
private def box17503_10_gram428_right : Option (Grid 11) := box17503_10_gram428_rightRows.map Grid.ofRows
private theorem box17503_10_gram428_right_eq : splitChild? row17503Orientation.signs box17503_10_gram428_run0 0 0 8 10 (-48642364048421) true = box17503_10_gram428_right := by decide +kernel

private theorem box17503_10_gram429_run : box17503_10_gram428_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram428_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram428_left

private def box17503_10_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram428_left 0 0 1 8 (150338341237739) false).map Grid.toRows)
private def box17503_10_gram429_left : Option (Grid 11) := box17503_10_gram429_leftRows.map Grid.ofRows
private theorem box17503_10_gram429_left_eq : splitChild? row17503Orientation.signs box17503_10_gram428_left 0 0 1 8 (150338341237739) false = box17503_10_gram429_left := by decide +kernel

private def box17503_10_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram428_left 0 0 1 8 (150338341237739) true).map Grid.toRows)
private def box17503_10_gram429_right : Option (Grid 11) := box17503_10_gram429_rightRows.map Grid.ofRows
private theorem box17503_10_gram429_right_eq : splitChild? row17503Orientation.signs box17503_10_gram428_left 0 0 1 8 (150338341237739) true = box17503_10_gram429_right := by decide +kernel

private def box17503_10_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram429_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_10_gram430_run0 : Option (Grid 11) := box17503_10_gram430_run0Rows.map Grid.ofRows
private theorem box17503_10_gram430_run0_eq : (box17503_10_gram429_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_10_gram430_run0 := by decide +kernel

private theorem box17503_10_gram430_run : box17503_10_gram429_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_10_gram430_run0 :=
  box17503_10_gram430_run0_eq

def box17503_10_gram430 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_10_gram430_checked : box17503_10_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram429_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram430_run (by decide +kernel)

private theorem box17503_10_gram431_run : box17503_10_gram429_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram429_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram429_right

private def box17503_10_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram429_right 0 0 1 10 (23591716447107) false).map Grid.toRows)
private def box17503_10_gram431_left : Option (Grid 11) := box17503_10_gram431_leftRows.map Grid.ofRows
private theorem box17503_10_gram431_left_eq : splitChild? row17503Orientation.signs box17503_10_gram429_right 0 0 1 10 (23591716447107) false = box17503_10_gram431_left := by decide +kernel

private def box17503_10_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram429_right 0 0 1 10 (23591716447107) true).map Grid.toRows)
private def box17503_10_gram431_right : Option (Grid 11) := box17503_10_gram431_rightRows.map Grid.ofRows
private theorem box17503_10_gram431_right_eq : splitChild? row17503Orientation.signs box17503_10_gram429_right 0 0 1 10 (23591716447107) true = box17503_10_gram431_right := by decide +kernel

private def box17503_10_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram431_left.bind (run row17503Orientation.signs 6 0x87a575a1518353a851a8a381))).map Grid.toRows)
private def box17503_10_gram432_run0 : Option (Grid 11) := box17503_10_gram432_run0Rows.map Grid.ofRows
private theorem box17503_10_gram432_run0_eq : (box17503_10_gram431_left.bind (run row17503Orientation.signs 6 0x87a575a1518353a851a8a381)) = box17503_10_gram432_run0 := by decide +kernel

private theorem box17503_10_gram432_run : box17503_10_gram431_left.bind (run row17503Orientation.signs 6 0x87a575a1518353a851a8a381) = box17503_10_gram432_run0 :=
  box17503_10_gram432_run0_eq

private def box17503_10_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram432_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram432_left : Option (Grid 11) := box17503_10_gram432_leftRows.map Grid.ofRows
private theorem box17503_10_gram432_left_eq : splitChild? row17503Orientation.signs box17503_10_gram432_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram432_left := by decide +kernel

private def box17503_10_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram432_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram432_right : Option (Grid 11) := box17503_10_gram432_rightRows.map Grid.ofRows
private theorem box17503_10_gram432_right_eq : splitChild? row17503Orientation.signs box17503_10_gram432_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram432_right := by decide +kernel

private def box17503_10_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram432_left.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a1875187a0875087918370838173807387a1))).map Grid.toRows)
private def box17503_10_gram433_run0 : Option (Grid 11) := box17503_10_gram433_run0Rows.map Grid.ofRows
private theorem box17503_10_gram433_run0_eq : (box17503_10_gram432_left.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a1875187a0875087918370838173807387a1)) = box17503_10_gram433_run0 := by decide +kernel

private def box17503_10_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram433_run0.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a187))).map Grid.toRows)
private def box17503_10_gram433_run8 : Option (Grid 11) := box17503_10_gram433_run8Rows.map Grid.ofRows
private theorem box17503_10_gram433_run8_eq : (box17503_10_gram433_run0.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a187)) = box17503_10_gram433_run8 := by decide +kernel

private def box17503_10_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram433_run8.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a1a9817481a871))).map Grid.toRows)
private def box17503_10_gram433_run16 : Option (Grid 11) := box17503_10_gram433_run16Rows.map Grid.ofRows
private theorem box17503_10_gram433_run16_eq : (box17503_10_gram433_run8.bind (run row17503Orientation.signs 8 0x9784976284a174a192a172a1a9817481a871)) = box17503_10_gram433_run16 := by decide +kernel

private def box17503_10_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram433_run16.bind (run row17503Orientation.signs 1 0x9784))).map Grid.toRows)
private def box17503_10_gram433_run24 : Option (Grid 11) := box17503_10_gram433_run24Rows.map Grid.ofRows
private theorem box17503_10_gram433_run24_eq : (box17503_10_gram433_run16.bind (run row17503Orientation.signs 1 0x9784)) = box17503_10_gram433_run24 := by decide +kernel

private theorem box17503_10_gram433_run : box17503_10_gram432_left.bind (run row17503Orientation.signs 25 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a1875187a0875087918370838173807387a1) = box17503_10_gram433_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a1875187a0875087918370838173807387a1 box17503_10_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a187 box17503_10_gram433_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9784976284a174a192a172a1a9817481a871 box17503_10_gram433_run16_eq (box17503_10_gram433_run24_eq)))

def box17503_10_gram433 : Tree 11 := .close 25 0x9784976284a174a192a172a1a9817481a871a251843121a0a25071a850a881a7a1875187a0875087918370838173807387a1
private theorem box17503_10_gram433_checked : box17503_10_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram433_run (by decide +kernel)

private def box17503_10_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram432_right.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_10_gram434_run0 : Option (Grid 11) := box17503_10_gram434_run0Rows.map Grid.ofRows
private theorem box17503_10_gram434_run0_eq : (box17503_10_gram432_right.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_10_gram434_run0 := by decide +kernel

private theorem box17503_10_gram434_run : box17503_10_gram432_right.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_10_gram434_run0 :=
  box17503_10_gram434_run0_eq

def box17503_10_gram434 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_10_gram434_checked : box17503_10_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram434_run (by decide +kernel)

def box17503_10_gram432 : Tree 11 := .split 6 0x87a575a1518353a851a8a381 8 10 (-73693011649734) box17503_10_gram433 box17503_10_gram434
private theorem box17503_10_gram432_checked : box17503_10_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram432_run box17503_10_gram432_left_eq box17503_10_gram432_right_eq box17503_10_gram433_checked box17503_10_gram434_checked

private theorem box17503_10_gram435_run : box17503_10_gram431_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram431_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram431_right

private def box17503_10_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram431_right 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram435_left : Option (Grid 11) := box17503_10_gram435_leftRows.map Grid.ofRows
private theorem box17503_10_gram435_left_eq : splitChild? row17503Orientation.signs box17503_10_gram431_right 0 0 8 10 (-73693011649734) false = box17503_10_gram435_left := by decide +kernel

private def box17503_10_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram431_right 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram435_right : Option (Grid 11) := box17503_10_gram435_rightRows.map Grid.ofRows
private theorem box17503_10_gram435_right_eq : splitChild? row17503Orientation.signs box17503_10_gram431_right 0 0 8 10 (-73693011649734) true = box17503_10_gram435_right := by decide +kernel

private def box17503_10_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram435_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_10_gram436_run0 : Option (Grid 11) := box17503_10_gram436_run0Rows.map Grid.ofRows
private theorem box17503_10_gram436_run0_eq : (box17503_10_gram435_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_10_gram436_run0 := by decide +kernel

private theorem box17503_10_gram436_run : box17503_10_gram435_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_10_gram436_run0 :=
  box17503_10_gram436_run0_eq

private def box17503_10_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram436_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram436_left : Option (Grid 11) := box17503_10_gram436_leftRows.map Grid.ofRows
private theorem box17503_10_gram436_left_eq : splitChild? row17503Orientation.signs box17503_10_gram436_run0 0 0 1 8 (174642295447019) false = box17503_10_gram436_left := by decide +kernel

private def box17503_10_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram436_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram436_right : Option (Grid 11) := box17503_10_gram436_rightRows.map Grid.ofRows
private theorem box17503_10_gram436_right_eq : splitChild? row17503Orientation.signs box17503_10_gram436_run0 0 0 1 8 (174642295447019) true = box17503_10_gram436_right := by decide +kernel

private def box17503_10_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram436_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431803171a851a881a787a39183a083a381))).map Grid.toRows)
private def box17503_10_gram437_run0 : Option (Grid 11) := box17503_10_gram437_run0Rows.map Grid.ofRows
private theorem box17503_10_gram437_run0_eq : (box17503_10_gram436_left.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431803171a851a881a787a39183a083a381)) = box17503_10_gram437_run0 := by decide +kernel

private def box17503_10_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram437_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431))).map Grid.toRows)
private def box17503_10_gram437_run8 : Option (Grid 11) := box17503_10_gram437_run8Rows.map Grid.ofRows
private theorem box17503_10_gram437_run8_eq : (box17503_10_gram437_run0.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431)) = box17503_10_gram437_run8 := by decide +kernel

private def box17503_10_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram437_run8.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a28572859184a97487a175a184a174a1))).map Grid.toRows)
private def box17503_10_gram437_run16 : Option (Grid 11) := box17503_10_gram437_run16Rows.map Grid.ofRows
private theorem box17503_10_gram437_run16_eq : (box17503_10_gram437_run8.bind (run row17503Orientation.signs 8 0xa21021a9a187a0879276a28572859184a97487a175a184a174a1)) = box17503_10_gram437_run16 := by decide +kernel

private def box17503_10_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram437_run16.bind (run row17503Orientation.signs 5 0xa21021a9a187a0879276))).map Grid.toRows)
private def box17503_10_gram437_run24 : Option (Grid 11) := box17503_10_gram437_run24Rows.map Grid.ofRows
private theorem box17503_10_gram437_run24_eq : (box17503_10_gram437_run16.bind (run row17503Orientation.signs 5 0xa21021a9a187a0879276)) = box17503_10_gram437_run24 := by decide +kernel

private theorem box17503_10_gram437_run : box17503_10_gram436_left.bind (run row17503Orientation.signs 29 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431803171a851a881a787a39183a083a381) = box17503_10_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431803171a851a881a787a39183a083a381 box17503_10_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431 box17503_10_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a187a0879276a28572859184a97487a175a184a174a1 box17503_10_gram437_run16_eq (box17503_10_gram437_run24_eq)))

def box17503_10_gram437 : Tree 11 := .close 29 0xa21021a9a187a0879276a28572859184a97487a175a184a174a182a197817481a081a871a25187318431803171a851a881a787a39183a083a381
private theorem box17503_10_gram437_checked : box17503_10_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram437_run (by decide +kernel)

private def box17503_10_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram436_right.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381a08175a887a3a08384a1a38184318031))).map Grid.toRows)
private def box17503_10_gram438_run0 : Option (Grid 11) := box17503_10_gram438_run0Rows.map Grid.ofRows
private theorem box17503_10_gram438_run0_eq : (box17503_10_gram436_right.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381a08175a887a3a08384a1a38184318031)) = box17503_10_gram438_run0 := by decide +kernel

private def box17503_10_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram438_run0.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381))).map Grid.toRows)
private def box17503_10_gram438_run8 : Option (Grid 11) := box17503_10_gram438_run8Rows.map Grid.ofRows
private theorem box17503_10_gram438_run8_eq : (box17503_10_gram438_run0.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381)) = box17503_10_gram438_run8 := by decide +kernel

private def box17503_10_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram438_run8.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a2514031))).map Grid.toRows)
private def box17503_10_gram438_run16 : Option (Grid 11) := box17503_10_gram438_run16Rows.map Grid.ofRows
private theorem box17503_10_gram438_run16_eq : (box17503_10_gram438_run8.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a2514031)) = box17503_10_gram438_run16 := by decide +kernel

private def box17503_10_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram438_run16.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251))).map Grid.toRows)
private def box17503_10_gram438_run24 : Option (Grid 11) := box17503_10_gram438_run24Rows.map Grid.ofRows
private theorem box17503_10_gram438_run24_eq : (box17503_10_gram438_run16.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251)) = box17503_10_gram438_run24 := by decide +kernel

private def box17503_10_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram438_run24.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a2514251))).map Grid.toRows)
private def box17503_10_gram438_run32 : Option (Grid 11) := box17503_10_gram438_run32Rows.map Grid.ofRows
private theorem box17503_10_gram438_run32_eq : (box17503_10_gram438_run24.bind (run row17503Orientation.signs 8 0x9276976297817251924121a091a242a1a2514251)) = box17503_10_gram438_run32 := by decide +kernel

private def box17503_10_gram438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram438_run32.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_10_gram438_run40 : Option (Grid 11) := box17503_10_gram438_run40Rows.map Grid.ofRows
private theorem box17503_10_gram438_run40_eq : (box17503_10_gram438_run32.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_10_gram438_run40 := by decide +kernel

private theorem box17503_10_gram438_run : box17503_10_gram436_right.bind (run row17503Orientation.signs 42 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381a08175a887a3a08384a1a38184318031) = box17503_10_gram438_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381a08175a887a3a08384a1a38184318031 box17503_10_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381 box17503_10_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a2514031 box17503_10_gram438_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251 box17503_10_gram438_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9276976297817251924121a091a242a1a2514251 box17503_10_gram438_run32_eq (box17503_10_gram438_run40_eq)))))

def box17503_10_gram438 : Tree 11 := .close 42 0x9276976297817251924121a091a242a1a251425121a0a9805187927675a154a172a1a251904121a05187918375a140a1a251403171a851a85187a087708387a175a14381a08175a887a3a08384a1a38184318031
private theorem box17503_10_gram438_checked : box17503_10_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram436_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram438_run (by decide +kernel)

def box17503_10_gram436 : Tree 11 := .split 3 0x518353a8a381 1 8 (174642295447019) box17503_10_gram437 box17503_10_gram438
private theorem box17503_10_gram436_checked : box17503_10_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram435_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram436_run box17503_10_gram436_left_eq box17503_10_gram436_right_eq box17503_10_gram437_checked box17503_10_gram438_checked

private def box17503_10_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram435_right.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a851a881a787a575a1518353a851a8a381))).map Grid.toRows)
private def box17503_10_gram439_run0 : Option (Grid 11) := box17503_10_gram439_run0Rows.map Grid.ofRows
private theorem box17503_10_gram439_run0_eq : (box17503_10_gram435_right.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a851a881a787a575a1518353a851a8a381)) = box17503_10_gram439_run0 := by decide +kernel

private def box17503_10_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram439_run0.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a8))).map Grid.toRows)
private def box17503_10_gram439_run8 : Option (Grid 11) := box17503_10_gram439_run8Rows.map Grid.ofRows
private theorem box17503_10_gram439_run8_eq : (box17503_10_gram439_run0.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a8)) = box17503_10_gram439_run8 := by decide +kernel

private def box17503_10_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram439_run8.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187))).map Grid.toRows)
private def box17503_10_gram439_run16 : Option (Grid 11) := box17503_10_gram439_run16Rows.map Grid.ofRows
private theorem box17503_10_gram439_run16_eq : (box17503_10_gram439_run8.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187)) = box17503_10_gram439_run16 := by decide +kernel

private def box17503_10_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram439_run16.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a250))).map Grid.toRows)
private def box17503_10_gram439_run24 : Option (Grid 11) := box17503_10_gram439_run24Rows.map Grid.ofRows
private theorem box17503_10_gram439_run24_eq : (box17503_10_gram439_run16.bind (run row17503Orientation.signs 8 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a250)) = box17503_10_gram439_run24 := by decide +kernel

private def box17503_10_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram439_run24.bind (run row17503Orientation.signs 7 0x9874976287a184a174a192a1a981))).map Grid.toRows)
private def box17503_10_gram439_run32 : Option (Grid 11) := box17503_10_gram439_run32Rows.map Grid.ofRows
private theorem box17503_10_gram439_run32_eq : (box17503_10_gram439_run24.bind (run row17503Orientation.signs 7 0x9874976287a184a174a192a1a981)) = box17503_10_gram439_run32 := by decide +kernel

private theorem box17503_10_gram439_run : box17503_10_gram435_right.bind (run row17503Orientation.signs 39 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a851a881a787a575a1518353a851a8a381) = box17503_10_gram439_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a851a881a787a575a1518353a851a8a381 box17503_10_gram439_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a8 box17503_10_gram439_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187 box17503_10_gram439_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a250 box17503_10_gram439_run24_eq (box17503_10_gram439_run32_eq))))

def box17503_10_gram439 : Tree 11 := .close 39 0x9874976287a184a174a192a1a98197817481a871a2517251843121a0a25075a891a871a851a850a881a7a1875187a0877083807387a175a1a871873171a851a881a787a575a1518353a851a8a381
private theorem box17503_10_gram439_checked : box17503_10_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram435_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram439_run (by decide +kernel)

def box17503_10_gram435 : Tree 11 := .split 0 0x0 8 10 (-73693011649734) box17503_10_gram436 box17503_10_gram439
private theorem box17503_10_gram435_checked : box17503_10_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram435_run box17503_10_gram435_left_eq box17503_10_gram435_right_eq box17503_10_gram436_checked box17503_10_gram439_checked

def box17503_10_gram431 : Tree 11 := .split 0 0x0 1 10 (23591716447107) box17503_10_gram432 box17503_10_gram435
private theorem box17503_10_gram431_checked : box17503_10_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram431_run box17503_10_gram431_left_eq box17503_10_gram431_right_eq box17503_10_gram432_checked box17503_10_gram435_checked

def box17503_10_gram429 : Tree 11 := .split 0 0x0 1 8 (150338341237739) box17503_10_gram430 box17503_10_gram431
private theorem box17503_10_gram429_checked : box17503_10_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram428_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram429_run box17503_10_gram429_left_eq box17503_10_gram429_right_eq box17503_10_gram430_checked box17503_10_gram431_checked

private def box17503_10_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram428_right.bind (run row17503Orientation.signs 8 0xa87387a1a381a831a387a87387a1a381))).map Grid.toRows)
private def box17503_10_gram440_run0 : Option (Grid 11) := box17503_10_gram440_run0Rows.map Grid.ofRows
private theorem box17503_10_gram440_run0_eq : (box17503_10_gram428_right.bind (run row17503Orientation.signs 8 0xa87387a1a381a831a387a87387a1a381)) = box17503_10_gram440_run0 := by decide +kernel

private theorem box17503_10_gram440_run : box17503_10_gram428_right.bind (run row17503Orientation.signs 8 0xa87387a1a381a831a387a87387a1a381) = box17503_10_gram440_run0 :=
  box17503_10_gram440_run0_eq

def box17503_10_gram440 : Tree 11 := .close 8 0xa87387a1a381a831a387a87387a1a381
private theorem box17503_10_gram440_checked : box17503_10_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram428_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram440_run (by decide +kernel)

def box17503_10_gram428 : Tree 11 := .split 1 0xa371 8 10 (-48642364048421) box17503_10_gram429 box17503_10_gram440
theorem box17503_10_gram428_checked : box17503_10_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram427_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram428_run box17503_10_gram428_left_eq box17503_10_gram428_right_eq box17503_10_gram429_checked box17503_10_gram440_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
