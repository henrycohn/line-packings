module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram497_run : box17503_13_gram496_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram496_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram496_left

private def box17503_13_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram496_left 0 0 1 8 (152147201492748) false).map Grid.toRows)
private def box17503_13_gram497_left : Option (Grid 11) := box17503_13_gram497_leftRows.map Grid.ofRows
private theorem box17503_13_gram497_left_eq : splitChild? row17503Orientation.signs box17503_13_gram496_left 0 0 1 8 (152147201492748) false = box17503_13_gram497_left := by decide +kernel

private def box17503_13_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram496_left 0 0 1 8 (152147201492748) true).map Grid.toRows)
private def box17503_13_gram497_right : Option (Grid 11) := box17503_13_gram497_rightRows.map Grid.ofRows
private theorem box17503_13_gram497_right_eq : splitChild? row17503Orientation.signs box17503_13_gram496_left 0 0 1 8 (152147201492748) true = box17503_13_gram497_right := by decide +kernel

private def box17503_13_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram497_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram498_run0 : Option (Grid 11) := box17503_13_gram498_run0Rows.map Grid.ofRows
private theorem box17503_13_gram498_run0_eq : (box17503_13_gram497_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram498_run0 := by decide +kernel

private theorem box17503_13_gram498_run : box17503_13_gram497_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram498_run0 :=
  box17503_13_gram498_run0_eq

def box17503_13_gram498 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram498_checked : box17503_13_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram497_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram498_run (by decide +kernel)

private theorem box17503_13_gram499_run : box17503_13_gram497_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram497_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram497_right

private def box17503_13_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram497_right 0 0 1 10 (26946558760064) false).map Grid.toRows)
private def box17503_13_gram499_left : Option (Grid 11) := box17503_13_gram499_leftRows.map Grid.ofRows
private theorem box17503_13_gram499_left_eq : splitChild? row17503Orientation.signs box17503_13_gram497_right 0 0 1 10 (26946558760064) false = box17503_13_gram499_left := by decide +kernel

private def box17503_13_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram497_right 0 0 1 10 (26946558760064) true).map Grid.toRows)
private def box17503_13_gram499_right : Option (Grid 11) := box17503_13_gram499_rightRows.map Grid.ofRows
private theorem box17503_13_gram499_right_eq : splitChild? row17503Orientation.signs box17503_13_gram497_right 0 0 1 10 (26946558760064) true = box17503_13_gram499_right := by decide +kernel

private theorem box17503_13_gram500_run : box17503_13_gram499_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram499_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram499_left

private def box17503_13_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram499_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram500_left : Option (Grid 11) := box17503_13_gram500_leftRows.map Grid.ofRows
private theorem box17503_13_gram500_left_eq : splitChild? row17503Orientation.signs box17503_13_gram499_left 0 0 8 10 (-76457783358415) false = box17503_13_gram500_left := by decide +kernel

private def box17503_13_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram499_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram500_right : Option (Grid 11) := box17503_13_gram500_rightRows.map Grid.ofRows
private theorem box17503_13_gram500_right_eq : splitChild? row17503Orientation.signs box17503_13_gram499_left 0 0 8 10 (-76457783358415) true = box17503_13_gram500_right := by decide +kernel

private def box17503_13_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram500_left.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a0419041403151a8518353a8a07343a1a381))).map Grid.toRows)
private def box17503_13_gram501_run0 : Option (Grid 11) := box17503_13_gram501_run0Rows.map Grid.ofRows
private theorem box17503_13_gram501_run0_eq : (box17503_13_gram500_left.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a0419041403151a8518353a8a07343a1a381)) = box17503_13_gram501_run0 := by decide +kernel

private def box17503_13_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram501_run0.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a041))).map Grid.toRows)
private def box17503_13_gram501_run8 : Option (Grid 11) := box17503_13_gram501_run8Rows.map Grid.ofRows
private theorem box17503_13_gram501_run8_eq : (box17503_13_gram501_run0.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a041)) = box17503_13_gram501_run8 := by decide +kernel

private def box17503_13_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram501_run8.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a8))).map Grid.toRows)
private def box17503_13_gram501_run16 : Option (Grid 11) := box17503_13_gram501_run16Rows.map Grid.ofRows
private theorem box17503_13_gram501_run16_eq : (box17503_13_gram501_run8.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a8)) = box17503_13_gram501_run16 := by decide +kernel

private def box17503_13_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram501_run16.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a1))).map Grid.toRows)
private def box17503_13_gram501_run24 : Option (Grid 11) := box17503_13_gram501_run24Rows.map Grid.ofRows
private theorem box17503_13_gram501_run24_eq : (box17503_13_gram501_run16.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a1)) = box17503_13_gram501_run24 := by decide +kernel

private def box17503_13_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram501_run24.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a2518431))).map Grid.toRows)
private def box17503_13_gram501_run32 : Option (Grid 11) := box17503_13_gram501_run32Rows.map Grid.ofRows
private theorem box17503_13_gram501_run32_eq : (box17503_13_gram501_run24.bind (run row17503Orientation.signs 8 0x7296978484a174a192a172a197817481a871a2518431)) = box17503_13_gram501_run32 := by decide +kernel

private def box17503_13_gram501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram501_run32.bind (run row17503Orientation.signs 3 0x7296978484a1))).map Grid.toRows)
private def box17503_13_gram501_run40 : Option (Grid 11) := box17503_13_gram501_run40Rows.map Grid.ofRows
private theorem box17503_13_gram501_run40_eq : (box17503_13_gram501_run32.bind (run row17503Orientation.signs 3 0x7296978484a1)) = box17503_13_gram501_run40 := by decide +kernel

private theorem box17503_13_gram501_run : box17503_13_gram500_left.bind (run row17503Orientation.signs 43 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a0419041403151a8518353a8a07343a1a381) = box17503_13_gram501_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a0419041403151a8518353a8a07343a1a381 box17503_13_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a041 box17503_13_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a8 box17503_13_gram501_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a1 box17503_13_gram501_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x7296978484a174a192a172a197817481a871a2518431 box17503_13_gram501_run32_eq (box17503_13_gram501_run40_eq)))))

def box17503_13_gram501 : Tree 11 := .close 43 0x7296978484a174a192a172a197817481a871a251843121a0a98081a7a1875187a087918487a175a184a1a25184318031703171a851a870a881a7518787a57083875375a1a0419041403151a8518353a8a07343a1a381
private theorem box17503_13_gram501_checked : box17503_13_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram500_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram501_run (by decide +kernel)

private def box17503_13_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram500_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram502_run0 : Option (Grid 11) := box17503_13_gram502_run0Rows.map Grid.ofRows
private theorem box17503_13_gram502_run0_eq : (box17503_13_gram500_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram502_run0 := by decide +kernel

private theorem box17503_13_gram502_run : box17503_13_gram500_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram502_run0 :=
  box17503_13_gram502_run0_eq

def box17503_13_gram502 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram502_checked : box17503_13_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram500_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram502_run (by decide +kernel)

def box17503_13_gram500 : Tree 11 := .split 0 0x0 8 10 (-76457783358415) box17503_13_gram501 box17503_13_gram502
private theorem box17503_13_gram500_checked : box17503_13_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram499_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram500_run box17503_13_gram500_left_eq box17503_13_gram500_right_eq box17503_13_gram501_checked box17503_13_gram502_checked

private theorem box17503_13_gram503_run : box17503_13_gram499_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram499_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram499_right

private def box17503_13_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram499_right 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram503_left : Option (Grid 11) := box17503_13_gram503_leftRows.map Grid.ofRows
private theorem box17503_13_gram503_left_eq : splitChild? row17503Orientation.signs box17503_13_gram499_right 0 0 8 10 (-76457783358415) false = box17503_13_gram503_left := by decide +kernel

private def box17503_13_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram499_right 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram503_right : Option (Grid 11) := box17503_13_gram503_rightRows.map Grid.ofRows
private theorem box17503_13_gram503_right_eq : splitChild? row17503Orientation.signs box17503_13_gram499_right 0 0 8 10 (-76457783358415) true = box17503_13_gram503_right := by decide +kernel

private def box17503_13_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram503_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_13_gram504_run0 : Option (Grid 11) := box17503_13_gram504_run0Rows.map Grid.ofRows
private theorem box17503_13_gram504_run0_eq : (box17503_13_gram503_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_13_gram504_run0 := by decide +kernel

private theorem box17503_13_gram504_run : box17503_13_gram503_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_13_gram504_run0 :=
  box17503_13_gram504_run0_eq

private def box17503_13_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram504_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram504_left : Option (Grid 11) := box17503_13_gram504_leftRows.map Grid.ofRows
private theorem box17503_13_gram504_left_eq : splitChild? row17503Orientation.signs box17503_13_gram504_run0 0 0 1 8 (176191523173517) false = box17503_13_gram504_left := by decide +kernel

private def box17503_13_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram504_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram504_right : Option (Grid 11) := box17503_13_gram504_rightRows.map Grid.ofRows
private theorem box17503_13_gram504_right_eq : splitChild? row17503Orientation.signs box17503_13_gram504_run0 0 0 1 8 (176191523173517) true = box17503_13_gram504_right := by decide +kernel

private def box17503_13_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram504_left.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a870a887a391835183a083a381a0818031))).map Grid.toRows)
private def box17503_13_gram505_run0 : Option (Grid 11) := box17503_13_gram505_run0Rows.map Grid.ofRows
private theorem box17503_13_gram505_run0_eq : (box17503_13_gram504_left.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a870a887a391835183a083a381a0818031)) = box17503_13_gram505_run0 := by decide +kernel

private def box17503_13_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram505_run0.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a8))).map Grid.toRows)
private def box17503_13_gram505_run8 : Option (Grid 11) := box17503_13_gram505_run8Rows.map Grid.ofRows
private theorem box17503_13_gram505_run8_eq : (box17503_13_gram505_run0.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a8)) = box17503_13_gram505_run8 := by decide +kernel

private def box17503_13_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram505_run8.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a187))).map Grid.toRows)
private def box17503_13_gram505_run16 : Option (Grid 11) := box17503_13_gram505_run16Rows.map Grid.ofRows
private theorem box17503_13_gram505_run16_eq : (box17503_13_gram505_run8.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a187)) = box17503_13_gram505_run16 := by decide +kernel

private def box17503_13_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram505_run16.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481))).map Grid.toRows)
private def box17503_13_gram505_run24 : Option (Grid 11) := box17503_13_gram505_run24Rows.map Grid.ofRows
private theorem box17503_13_gram505_run24_eq : (box17503_13_gram505_run16.bind (run row17503Orientation.signs 8 0x721021a9927672859184a974708375a184a174a197817481)) = box17503_13_gram505_run24 := by decide +kernel

private def box17503_13_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram505_run24.bind (run row17503Orientation.signs 4 0x721021a992767285))).map Grid.toRows)
private def box17503_13_gram505_run32 : Option (Grid 11) := box17503_13_gram505_run32Rows.map Grid.ofRows
private theorem box17503_13_gram505_run32_eq : (box17503_13_gram505_run24.bind (run row17503Orientation.signs 4 0x721021a992767285)) = box17503_13_gram505_run32 := by decide +kernel

private theorem box17503_13_gram505_run : box17503_13_gram504_left.bind (run row17503Orientation.signs 36 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a870a887a391835183a083a381a0818031) = box17503_13_gram505_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a870a887a391835183a083a381a0818031 box17503_13_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a8 box17503_13_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a187 box17503_13_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x721021a9927672859184a974708375a184a174a197817481 box17503_13_gram505_run24_eq (box17503_13_gram505_run32_eq))))

def box17503_13_gram505 : Tree 11 := .close 36 0x721021a9927672859184a974708375a184a174a197817481a871a25184a082a021a071a881a7a1875187a08787a175a140a1a081a25151a870a887a391835183a083a381a0818031
private theorem box17503_13_gram505_checked : box17503_13_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram504_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram505_run (by decide +kernel)

private def box17503_13_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram504_right.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a8918351834381a08153a8a08384a1a38184318031))).map Grid.toRows)
private def box17503_13_gram506_run0 : Option (Grid 11) := box17503_13_gram506_run0Rows.map Grid.ofRows
private theorem box17503_13_gram506_run0_eq : (box17503_13_gram504_right.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a8918351834381a08153a8a08384a1a38184318031)) = box17503_13_gram506_run0 := by decide +kernel

private def box17503_13_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run0.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a891835183))).map Grid.toRows)
private def box17503_13_gram506_run8 : Option (Grid 11) := box17503_13_gram506_run8Rows.map Grid.ofRows
private theorem box17503_13_gram506_run8_eq : (box17503_13_gram506_run0.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a891835183)) = box17503_13_gram506_run8 := by decide +kernel

private def box17503_13_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run8.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087))).map Grid.toRows)
private def box17503_13_gram506_run16 : Option (Grid 11) := box17503_13_gram506_run16Rows.map Grid.ofRows
private theorem box17503_13_gram506_run16_eq : (box17503_13_gram506_run8.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087)) = box17503_13_gram506_run16 := by decide +kernel

private def box17503_13_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run16.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a251))).map Grid.toRows)
private def box17503_13_gram506_run24 : Option (Grid 11) := box17503_13_gram506_run24Rows.map Grid.ofRows
private theorem box17503_13_gram506_run24_eq : (box17503_13_gram506_run16.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a251)) = box17503_13_gram506_run24 := by decide +kernel

private def box17503_13_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run24.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a1))).map Grid.toRows)
private def box17503_13_gram506_run32 : Option (Grid 11) := box17503_13_gram506_run32Rows.map Grid.ofRows
private theorem box17503_13_gram506_run32_eq : (box17503_13_gram506_run24.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a1)) = box17503_13_gram506_run32 := by decide +kernel

private def box17503_13_gram506_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run32.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a9805187))).map Grid.toRows)
private def box17503_13_gram506_run40 : Option (Grid 11) := box17503_13_gram506_run40Rows.map Grid.ofRows
private theorem box17503_13_gram506_run40_eq : (box17503_13_gram506_run32.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a9805187)) = box17503_13_gram506_run40 := by decide +kernel

private def box17503_13_gram506_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run40.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210))).map Grid.toRows)
private def box17503_13_gram506_run48 : Option (Grid 11) := box17503_13_gram506_run48Rows.map Grid.ofRows
private theorem box17503_13_gram506_run48_eq : (box17503_13_gram506_run40.bind (run row17503Orientation.signs 8 0xa2519041403121a043a791a2a251a32121a0a9803210)) = box17503_13_gram506_run48 := by decide +kernel

private def box17503_13_gram506_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_run48.bind (run row17503Orientation.signs 3 0xa25190414031))).map Grid.toRows)
private def box17503_13_gram506_run56 : Option (Grid 11) := box17503_13_gram506_run56Rows.map Grid.ofRows
private theorem box17503_13_gram506_run56_eq : (box17503_13_gram506_run48.bind (run row17503Orientation.signs 3 0xa25190414031)) = box17503_13_gram506_run56 := by decide +kernel

private theorem box17503_13_gram506_run : box17503_13_gram504_right.bind (run row17503Orientation.signs 59 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a8918351834381a08153a8a08384a1a38184318031) = box17503_13_gram506_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a8918351834381a08153a8a08384a1a38184318031 box17503_13_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 43 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a891835183 box17503_13_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 35 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087 box17503_13_gram506_run16_eq (run_from_eq row17503Orientation.signs 8 27 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a251 box17503_13_gram506_run24_eq (run_from_eq row17503Orientation.signs 8 19 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a1 box17503_13_gram506_run32_eq (run_from_eq row17503Orientation.signs 8 11 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a9805187 box17503_13_gram506_run40_eq (run_from_eq row17503Orientation.signs 8 3 0xa2519041403121a043a791a2a251a32121a0a9803210 box17503_13_gram506_run48_eq (box17503_13_gram506_run56_eq)))))))

private def box17503_13_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram506_run56 0 0 1 10 (39324364909651) false).map Grid.toRows)
private def box17503_13_gram506_left : Option (Grid 11) := box17503_13_gram506_leftRows.map Grid.ofRows
private theorem box17503_13_gram506_left_eq : splitChild? row17503Orientation.signs box17503_13_gram506_run56 0 0 1 10 (39324364909651) false = box17503_13_gram506_left := by decide +kernel

private def box17503_13_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram506_run56 0 0 1 10 (39324364909651) true).map Grid.toRows)
private def box17503_13_gram506_right : Option (Grid 11) := box17503_13_gram506_rightRows.map Grid.ofRows
private theorem box17503_13_gram506_right_eq : splitChild? row17503Orientation.signs box17503_13_gram506_run56 0 0 1 10 (39324364909651) true = box17503_13_gram506_right := by decide +kernel

private def box17503_13_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_left.bind (run row17503Orientation.signs 8 0x9276976272a19781924191a287a142a1a25121a0))).map Grid.toRows)
private def box17503_13_gram507_run0 : Option (Grid 11) := box17503_13_gram507_run0Rows.map Grid.ofRows
private theorem box17503_13_gram507_run0_eq : (box17503_13_gram506_left.bind (run row17503Orientation.signs 8 0x9276976272a19781924191a287a142a1a25121a0)) = box17503_13_gram507_run0 := by decide +kernel

private def box17503_13_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram507_run0.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_13_gram507_run8 : Option (Grid 11) := box17503_13_gram507_run8Rows.map Grid.ofRows
private theorem box17503_13_gram507_run8_eq : (box17503_13_gram507_run0.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_13_gram507_run8 := by decide +kernel

private theorem box17503_13_gram507_run : box17503_13_gram506_left.bind (run row17503Orientation.signs 10 0x9276976272a19781924191a287a142a1a25121a0) = box17503_13_gram507_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9276976272a19781924191a287a142a1a25121a0 box17503_13_gram507_run0_eq (box17503_13_gram507_run8_eq)

def box17503_13_gram507 : Tree 11 := .close 10 0x9276976272a19781924191a287a142a1a25121a0
private theorem box17503_13_gram507_checked : box17503_13_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram506_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram507_run (by decide +kernel)

private def box17503_13_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram506_right.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a174a142a140a1a251a32121a0a9803210))).map Grid.toRows)
private def box17503_13_gram508_run0 : Option (Grid 11) := box17503_13_gram508_run0Rows.map Grid.ofRows
private theorem box17503_13_gram508_run0_eq : (box17503_13_gram506_right.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a174a142a140a1a251a32121a0a9803210)) = box17503_13_gram508_run0 := by decide +kernel

private def box17503_13_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram508_run0.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a1))).map Grid.toRows)
private def box17503_13_gram508_run8 : Option (Grid 11) := box17503_13_gram508_run8Rows.map Grid.ofRows
private theorem box17503_13_gram508_run8_eq : (box17503_13_gram508_run0.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a1)) = box17503_13_gram508_run8 := by decide +kernel

private def box17503_13_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram508_run8.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041))).map Grid.toRows)
private def box17503_13_gram508_run16 : Option (Grid 11) := box17503_13_gram508_run16Rows.map Grid.ofRows
private theorem box17503_13_gram508_run16_eq : (box17503_13_gram508_run8.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041)) = box17503_13_gram508_run16 := by decide +kernel

private def box17503_13_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram508_run16.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a9809276))).map Grid.toRows)
private def box17503_13_gram508_run24 : Option (Grid 11) := box17503_13_gram508_run24Rows.map Grid.ofRows
private theorem box17503_13_gram508_run24_eq : (box17503_13_gram508_run16.bind (run row17503Orientation.signs 8 0x9142913242a121a942989276a97497629781924391a282a021a0a9809276)) = box17503_13_gram508_run24 := by decide +kernel

private def box17503_13_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram508_run24.bind (run row17503Orientation.signs 7 0x9142913242a121a942989276a974))).map Grid.toRows)
private def box17503_13_gram508_run32 : Option (Grid 11) := box17503_13_gram508_run32Rows.map Grid.ofRows
private theorem box17503_13_gram508_run32_eq : (box17503_13_gram508_run24.bind (run row17503Orientation.signs 7 0x9142913242a121a942989276a974)) = box17503_13_gram508_run32 := by decide +kernel

private theorem box17503_13_gram508_run : box17503_13_gram506_right.bind (run row17503Orientation.signs 39 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a174a142a140a1a251a32121a0a9803210) = box17503_13_gram508_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a174a142a140a1a251a32121a0a9803210 box17503_13_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a1 box17503_13_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041 box17503_13_gram508_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9142913242a121a942989276a97497629781924391a282a021a0a9809276 box17503_13_gram508_run24_eq (box17503_13_gram508_run32_eq))))

def box17503_13_gram508 : Tree 11 := .close 39 0x9142913242a121a942989276a97497629781924391a282a021a0a980927693849762906272a14381a25192419041403121a043a7518791a2607275a184a174a142a140a1a251a32121a0a9803210
private theorem box17503_13_gram508_checked : box17503_13_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram506_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram508_run (by decide +kernel)

def box17503_13_gram506 : Tree 11 := .split 59 0xa2519041403121a043a791a2a251a32121a0a9803210a251904121a091a2a25121a0a98051879276a25172514251904121a075a174a17451a25121a05187918375a154a1a25121a0518775a140a19381a2515187a087708387a187a575a1403151a8918351834381a08153a8a08384a1a38184318031 1 10 (39324364909651) box17503_13_gram507 box17503_13_gram508
private theorem box17503_13_gram506_checked : box17503_13_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram504_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram506_run box17503_13_gram506_left_eq box17503_13_gram506_right_eq box17503_13_gram507_checked box17503_13_gram508_checked

def box17503_13_gram504 : Tree 11 := .split 2 0x53a8a381 1 8 (176191523173517) box17503_13_gram505 box17503_13_gram506
private theorem box17503_13_gram504_checked : box17503_13_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram503_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram504_run box17503_13_gram504_left_eq box17503_13_gram504_right_eq box17503_13_gram505_checked box17503_13_gram506_checked

private def box17503_13_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram503_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_13_gram509_run0 : Option (Grid 11) := box17503_13_gram509_run0Rows.map Grid.ofRows
private theorem box17503_13_gram509_run0_eq : (box17503_13_gram503_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_13_gram509_run0 := by decide +kernel

private theorem box17503_13_gram509_run : box17503_13_gram503_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_13_gram509_run0 :=
  box17503_13_gram509_run0_eq

private def box17503_13_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram509_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram509_left : Option (Grid 11) := box17503_13_gram509_leftRows.map Grid.ofRows
private theorem box17503_13_gram509_left_eq : splitChild? row17503Orientation.signs box17503_13_gram509_run0 0 0 1 8 (176191523173517) false = box17503_13_gram509_left := by decide +kernel

private def box17503_13_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram509_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram509_right : Option (Grid 11) := box17503_13_gram509_rightRows.map Grid.ofRows
private theorem box17503_13_gram509_right_eq : splitChild? row17503Orientation.signs box17503_13_gram509_run0 0 0 1 8 (176191523173517) true = box17503_13_gram509_right := by decide +kernel

private def box17503_13_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram509_left.bind (run row17503Orientation.signs 2 0xa87387a1))).map Grid.toRows)
private def box17503_13_gram510_run0 : Option (Grid 11) := box17503_13_gram510_run0Rows.map Grid.ofRows
private theorem box17503_13_gram510_run0_eq : (box17503_13_gram509_left.bind (run row17503Orientation.signs 2 0xa87387a1)) = box17503_13_gram510_run0 := by decide +kernel

private theorem box17503_13_gram510_run : box17503_13_gram509_left.bind (run row17503Orientation.signs 2 0xa87387a1) = box17503_13_gram510_run0 :=
  box17503_13_gram510_run0_eq

def box17503_13_gram510 : Tree 11 := .close 2 0xa87387a1
private theorem box17503_13_gram510_checked : box17503_13_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram509_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram510_run (by decide +kernel)

private def box17503_13_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram509_right.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a871873171a851a887a3918384a1a38184318031))).map Grid.toRows)
private def box17503_13_gram511_run0 : Option (Grid 11) := box17503_13_gram511_run0Rows.map Grid.ofRows
private theorem box17503_13_gram511_run0_eq : (box17503_13_gram509_right.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a871873171a851a887a3918384a1a38184318031)) = box17503_13_gram511_run0 := by decide +kernel

private def box17503_13_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram511_run0.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a8718731))).map Grid.toRows)
private def box17503_13_gram511_run8 : Option (Grid 11) := box17503_13_gram511_run8Rows.map Grid.ofRows
private theorem box17503_13_gram511_run8_eq : (box17503_13_gram511_run0.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a8718731)) = box17503_13_gram511_run8 := by decide +kernel

private def box17503_13_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram511_run8.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a0875087))).map Grid.toRows)
private def box17503_13_gram511_run16 : Option (Grid 11) := box17503_13_gram511_run16Rows.map Grid.ofRows
private theorem box17503_13_gram511_run16_eq : (box17503_13_gram511_run8.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a0875087)) = box17503_13_gram511_run16 := by decide +kernel

private def box17503_13_gram511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram511_run16.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a8))).map Grid.toRows)
private def box17503_13_gram511_run24 : Option (Grid 11) := box17503_13_gram511_run24Rows.map Grid.ofRows
private theorem box17503_13_gram511_run24_eq : (box17503_13_gram511_run16.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a8)) = box17503_13_gram511_run24 := by decide +kernel

private def box17503_13_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram511_run24.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a1))).map Grid.toRows)
private def box17503_13_gram511_run32 : Option (Grid 11) := box17503_13_gram511_run32Rows.map Grid.ofRows
private theorem box17503_13_gram511_run32_eq : (box17503_13_gram511_run24.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a1)) = box17503_13_gram511_run32 := by decide +kernel

private def box17503_13_gram511_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram511_run32.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a08750879276))).map Grid.toRows)
private def box17503_13_gram511_run40 : Option (Grid 11) := box17503_13_gram511_run40Rows.map Grid.ofRows
private theorem box17503_13_gram511_run40_eq : (box17503_13_gram511_run32.bind (run row17503Orientation.signs 8 0xa051502121a0512021a9a1875187a08750879276)) = box17503_13_gram511_run40 := by decide +kernel

private def box17503_13_gram511_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram511_run40.bind (run row17503Orientation.signs 2 0xa0515021))).map Grid.toRows)
private def box17503_13_gram511_run48 : Option (Grid 11) := box17503_13_gram511_run48Rows.map Grid.ofRows
private theorem box17503_13_gram511_run48_eq : (box17503_13_gram511_run40.bind (run row17503Orientation.signs 2 0xa0515021)) = box17503_13_gram511_run48 := by decide +kernel

private theorem box17503_13_gram511_run : box17503_13_gram509_right.bind (run row17503Orientation.signs 50 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a871873171a851a887a3918384a1a38184318031) = box17503_13_gram511_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a871873171a851a887a3918384a1a38184318031 box17503_13_gram511_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a8718731 box17503_13_gram511_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a0875087 box17503_13_gram511_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a8 box17503_13_gram511_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a1 box17503_13_gram511_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa051502121a0512021a9a1875187a08750879276 box17503_13_gram511_run40_eq (box17503_13_gram511_run48_eq))))))

def box17503_13_gram511 : Tree 11 := .close 50 0xa051502121a0512021a9a1875187a0875087927697859184a974957487a175a184a174a154a19781a871a25172517031215075a871a851a850a881a7a1875187a08750879183708387a175a174819381a871873171a851a887a3918384a1a38184318031
private theorem box17503_13_gram511_checked : box17503_13_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram509_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram511_run (by decide +kernel)

def box17503_13_gram509 : Tree 11 := .split 3 0x518353a8a381 1 8 (176191523173517) box17503_13_gram510 box17503_13_gram511
private theorem box17503_13_gram509_checked : box17503_13_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram503_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram509_run box17503_13_gram509_left_eq box17503_13_gram509_right_eq box17503_13_gram510_checked box17503_13_gram511_checked

def box17503_13_gram503 : Tree 11 := .split 0 0x0 8 10 (-76457783358415) box17503_13_gram504 box17503_13_gram509
private theorem box17503_13_gram503_checked : box17503_13_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram499_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram503_run box17503_13_gram503_left_eq box17503_13_gram503_right_eq box17503_13_gram504_checked box17503_13_gram509_checked

def box17503_13_gram499 : Tree 11 := .split 0 0x0 1 10 (26946558760064) box17503_13_gram500 box17503_13_gram503
private theorem box17503_13_gram499_checked : box17503_13_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram497_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram499_run box17503_13_gram499_left_eq box17503_13_gram499_right_eq box17503_13_gram500_checked box17503_13_gram503_checked

def box17503_13_gram497 : Tree 11 := .split 0 0x0 1 8 (152147201492748) box17503_13_gram498 box17503_13_gram499
theorem box17503_13_gram497_checked : box17503_13_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram496_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram497_run box17503_13_gram497_left_eq box17503_13_gram497_right_eq box17503_13_gram498_checked box17503_13_gram499_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
