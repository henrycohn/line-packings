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
private def box17503_1_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram407_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_1_gram429_run0 : Option (Grid 11) := box17503_1_gram429_run0Rows.map Grid.ofRows
private theorem box17503_1_gram429_run0_eq : (box17503_1_gram407_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_1_gram429_run0 := by decide +kernel

private theorem box17503_1_gram429_run : box17503_1_gram407_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_1_gram429_run0 :=
  box17503_1_gram429_run0_eq

private def box17503_1_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram429_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram429_left : Option (Grid 11) := box17503_1_gram429_leftRows.map Grid.ofRows
private theorem box17503_1_gram429_left_eq : splitChild? row17503Orientation.signs box17503_1_gram429_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram429_left := by decide +kernel

private def box17503_1_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram429_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram429_right : Option (Grid 11) := box17503_1_gram429_rightRows.map Grid.ofRows
private theorem box17503_1_gram429_right_eq : splitChild? row17503Orientation.signs box17503_1_gram429_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram429_right := by decide +kernel

private def box17503_1_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram429_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_1_gram430_run0 : Option (Grid 11) := box17503_1_gram430_run0Rows.map Grid.ofRows
private theorem box17503_1_gram430_run0_eq : (box17503_1_gram429_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_1_gram430_run0 := by decide +kernel

private theorem box17503_1_gram430_run : box17503_1_gram429_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_1_gram430_run0 :=
  box17503_1_gram430_run0_eq

private def box17503_1_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram430_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram430_left : Option (Grid 11) := box17503_1_gram430_leftRows.map Grid.ofRows
private theorem box17503_1_gram430_left_eq : splitChild? row17503Orientation.signs box17503_1_gram430_run0 0 0 1 8 (119903842321146) false = box17503_1_gram430_left := by decide +kernel

private def box17503_1_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram430_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram430_right : Option (Grid 11) := box17503_1_gram430_rightRows.map Grid.ofRows
private theorem box17503_1_gram430_right_eq : splitChild? row17503Orientation.signs box17503_1_gram430_run0 0 0 1 8 (119903842321146) true = box17503_1_gram430_right := by decide +kernel

private def box17503_1_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram430_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_1_gram431_run0 : Option (Grid 11) := box17503_1_gram431_run0Rows.map Grid.ofRows
private theorem box17503_1_gram431_run0_eq : (box17503_1_gram430_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_1_gram431_run0 := by decide +kernel

private theorem box17503_1_gram431_run : box17503_1_gram430_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_1_gram431_run0 :=
  box17503_1_gram431_run0_eq

private def box17503_1_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram431_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram431_left : Option (Grid 11) := box17503_1_gram431_leftRows.map Grid.ofRows
private theorem box17503_1_gram431_left_eq : splitChild? row17503Orientation.signs box17503_1_gram431_run0 0 0 1 10 (130282393000512) false = box17503_1_gram431_left := by decide +kernel

private def box17503_1_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram431_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram431_right : Option (Grid 11) := box17503_1_gram431_rightRows.map Grid.ofRows
private theorem box17503_1_gram431_right_eq : splitChild? row17503Orientation.signs box17503_1_gram431_run0 0 0 1 10 (130282393000512) true = box17503_1_gram431_right := by decide +kernel

private def box17503_1_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram431_left.bind (run row17503Orientation.signs 3 0xa981a081a041))).map Grid.toRows)
private def box17503_1_gram432_run0 : Option (Grid 11) := box17503_1_gram432_run0Rows.map Grid.ofRows
private theorem box17503_1_gram432_run0_eq : (box17503_1_gram431_left.bind (run row17503Orientation.signs 3 0xa981a081a041)) = box17503_1_gram432_run0 := by decide +kernel

private theorem box17503_1_gram432_run : box17503_1_gram431_left.bind (run row17503Orientation.signs 3 0xa981a081a041) = box17503_1_gram432_run0 :=
  box17503_1_gram432_run0_eq

private def box17503_1_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram432_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram432_left : Option (Grid 11) := box17503_1_gram432_leftRows.map Grid.ofRows
private theorem box17503_1_gram432_left_eq : splitChild? row17503Orientation.signs box17503_1_gram432_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram432_left := by decide +kernel

private def box17503_1_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram432_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram432_right : Option (Grid 11) := box17503_1_gram432_rightRows.map Grid.ofRows
private theorem box17503_1_gram432_right_eq : splitChild? row17503Orientation.signs box17503_1_gram432_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram432_right := by decide +kernel

private def box17503_1_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram432_left.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25142a0218051a850a882a5a285a081408184a0))).map Grid.toRows)
private def box17503_1_gram433_run0 : Option (Grid 11) := box17503_1_gram433_run0Rows.map Grid.ofRows
private theorem box17503_1_gram433_run0_eq : (box17503_1_gram432_left.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25142a0218051a850a882a5a285a081408184a0)) = box17503_1_gram433_run0 := by decide +kernel

private def box17503_1_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram433_run0.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25142a0))).map Grid.toRows)
private def box17503_1_gram433_run8 : Option (Grid 11) := box17503_1_gram433_run8Rows.map Grid.ofRows
private theorem box17503_1_gram433_run8_eq : (box17503_1_gram433_run0.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25142a0)) = box17503_1_gram433_run8 := by decide +kernel

private def box17503_1_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram433_run8.bind (run row17503Orientation.signs 4 0x4296928182a06480))).map Grid.toRows)
private def box17503_1_gram433_run16 : Option (Grid 11) := box17503_1_gram433_run16Rows.map Grid.ofRows
private theorem box17503_1_gram433_run16_eq : (box17503_1_gram433_run8.bind (run row17503Orientation.signs 4 0x4296928182a06480)) = box17503_1_gram433_run16 := by decide +kernel

private theorem box17503_1_gram433_run : box17503_1_gram432_left.bind (run row17503Orientation.signs 20 0x4296928182a06480428064209184605292a14281a25142a0218051a850a882a5a285a081408184a0) = box17503_1_gram433_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4296928182a06480428064209184605292a14281a25142a0218051a850a882a5a285a081408184a0 box17503_1_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4296928182a06480428064209184605292a14281a25142a0 box17503_1_gram433_run8_eq (box17503_1_gram433_run16_eq))

def box17503_1_gram433 : Tree 11 := .close 20 0x4296928182a06480428064209184605292a14281a25142a0218051a850a882a5a285a081408184a0
private theorem box17503_1_gram433_checked : box17503_1_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram433_run (by decide +kernel)

private def box17503_1_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram432_right.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a850a8918487a384a1a381a081408184a0))).map Grid.toRows)
private def box17503_1_gram434_run0 : Option (Grid 11) := box17503_1_gram434_run0Rows.map Grid.ofRows
private theorem box17503_1_gram434_run0_eq : (box17503_1_gram432_right.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a850a8918487a384a1a381a081408184a0)) = box17503_1_gram434_run0 := by decide +kernel

private def box17503_1_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram434_run0.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a8))).map Grid.toRows)
private def box17503_1_gram434_run8 : Option (Grid 11) := box17503_1_gram434_run8Rows.map Grid.ofRows
private theorem box17503_1_gram434_run8_eq : (box17503_1_gram434_run0.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a8)) = box17503_1_gram434_run8 := by decide +kernel

private def box17503_1_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram434_run8.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a9817481))).map Grid.toRows)
private def box17503_1_gram434_run16 : Option (Grid 11) := box17503_1_gram434_run16Rows.map Grid.ofRows
private theorem box17503_1_gram434_run16_eq : (box17503_1_gram434_run8.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a9817481)) = box17503_1_gram434_run16 := by decide +kernel

private def box17503_1_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram434_run16.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a49184))).map Grid.toRows)
private def box17503_1_gram434_run24 : Option (Grid 11) := box17503_1_gram434_run24Rows.map Grid.ofRows
private theorem box17503_1_gram434_run24_eq : (box17503_1_gram434_run16.bind (run row17503Orientation.signs 8 0x9076608486929762978192817281703182a0918071a49184)) = box17503_1_gram434_run24 := by decide +kernel

private def box17503_1_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram434_run24.bind (run row17503Orientation.signs 4 0x9076608486929762))).map Grid.toRows)
private def box17503_1_gram434_run32 : Option (Grid 11) := box17503_1_gram434_run32Rows.map Grid.ofRows
private theorem box17503_1_gram434_run32_eq : (box17503_1_gram434_run24.bind (run row17503Orientation.signs 4 0x9076608486929762)) = box17503_1_gram434_run32 := by decide +kernel

private theorem box17503_1_gram434_run : box17503_1_gram432_right.bind (run row17503Orientation.signs 36 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a850a8918487a384a1a381a081408184a0) = box17503_1_gram434_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a850a8918487a384a1a381a081408184a0 box17503_1_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a8 box17503_1_gram434_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a9817481 box17503_1_gram434_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9076608486929762978192817281703182a0918071a49184 box17503_1_gram434_run24_eq (box17503_1_gram434_run32_eq))))

def box17503_1_gram434 : Tree 11 := .close 36 0x9076608486929762978192817281703182a0918071a4918490849062605287a174a192a1a98174814081a251904184a02180215051a870a850a8918487a384a1a381a081408184a0
private theorem box17503_1_gram434_checked : box17503_1_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram434_run (by decide +kernel)

def box17503_1_gram432 : Tree 11 := .split 3 0xa981a081a041 8 10 (-130282393000512) box17503_1_gram433 box17503_1_gram434
private theorem box17503_1_gram432_checked : box17503_1_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram431_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram432_run box17503_1_gram432_left_eq box17503_1_gram432_right_eq box17503_1_gram433_checked box17503_1_gram434_checked

private def box17503_1_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram431_right.bind (run row17503Orientation.signs 8 0xa0419031a9819381408191a451a484a1))).map Grid.toRows)
private def box17503_1_gram435_run0 : Option (Grid 11) := box17503_1_gram435_run0Rows.map Grid.ofRows
private theorem box17503_1_gram435_run0_eq : (box17503_1_gram431_right.bind (run row17503Orientation.signs 8 0xa0419031a9819381408191a451a484a1)) = box17503_1_gram435_run0 := by decide +kernel

private theorem box17503_1_gram435_run : box17503_1_gram431_right.bind (run row17503Orientation.signs 8 0xa0419031a9819381408191a451a484a1) = box17503_1_gram435_run0 :=
  box17503_1_gram435_run0_eq

private def box17503_1_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram435_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram435_left : Option (Grid 11) := box17503_1_gram435_leftRows.map Grid.ofRows
private theorem box17503_1_gram435_left_eq : splitChild? row17503Orientation.signs box17503_1_gram435_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram435_left := by decide +kernel

private def box17503_1_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram435_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram435_right : Option (Grid 11) := box17503_1_gram435_rightRows.map Grid.ofRows
private theorem box17503_1_gram435_right_eq : splitChild? row17503Orientation.signs box17503_1_gram435_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram435_right := by decide +kernel

private def box17503_1_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram435_left.bind (run row17503Orientation.signs 8 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a891a851a850a882a590a1a981a381a081))).map Grid.toRows)
private def box17503_1_gram436_run0 : Option (Grid 11) := box17503_1_gram436_run0Rows.map Grid.ofRows
private theorem box17503_1_gram436_run0_eq : (box17503_1_gram435_left.bind (run row17503Orientation.signs 8 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a891a851a850a882a590a1a981a381a081)) = box17503_1_gram436_run0 := by decide +kernel

private def box17503_1_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram436_run0.bind (run row17503Orientation.signs 8 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a8))).map Grid.toRows)
private def box17503_1_gram436_run8 : Option (Grid 11) := box17503_1_gram436_run8Rows.map Grid.ofRows
private theorem box17503_1_gram436_run8_eq : (box17503_1_gram436_run0.bind (run row17503Orientation.signs 8 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a8)) = box17503_1_gram436_run8 := by decide +kernel

private def box17503_1_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram436_run8.bind (run row17503Orientation.signs 8 0x8092905292a1823191802130321021a932a8a28595439052928182a0a980))).map Grid.toRows)
private def box17503_1_gram436_run16 : Option (Grid 11) := box17503_1_gram436_run16Rows.map Grid.ofRows
private theorem box17503_1_gram436_run16_eq : (box17503_1_gram436_run8.bind (run row17503Orientation.signs 8 0x8092905292a1823191802130321021a932a8a28595439052928182a0a980)) = box17503_1_gram436_run16 := by decide +kernel

private def box17503_1_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram436_run16.bind (run row17503Orientation.signs 7 0x8092905292a18231918021303210))).map Grid.toRows)
private def box17503_1_gram436_run24 : Option (Grid 11) := box17503_1_gram436_run24Rows.map Grid.ofRows
private theorem box17503_1_gram436_run24_eq : (box17503_1_gram436_run16.bind (run row17503Orientation.signs 7 0x8092905292a18231918021303210)) = box17503_1_gram436_run24 := by decide +kernel

private theorem box17503_1_gram436_run : box17503_1_gram435_left.bind (run row17503Orientation.signs 31 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a891a851a850a882a590a1a981a381a081) = box17503_1_gram436_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a891a851a850a882a590a1a981a381a081 box17503_1_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a8 box17503_1_gram436_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8092905292a1823191802130321021a932a8a28595439052928182a0a980 box17503_1_gram436_run16_eq (box17503_1_gram436_run24_eq)))

def box17503_1_gram436 : Tree 11 := .close 31 0x8092905292a1823191802130321021a932a8a28595439052928182a0a98054a192a143819081a2519580218053a891a851a850a882a590a1a981a381a081
private theorem box17503_1_gram436_checked : box17503_1_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram435_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram436_run (by decide +kernel)

private def box17503_1_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram435_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2859543438182a054a1a2512180215053a851a850a884a1a081))).map Grid.toRows)
private def box17503_1_gram437_run0 : Option (Grid 11) := box17503_1_gram437_run0Rows.map Grid.ofRows
private theorem box17503_1_gram437_run0_eq : (box17503_1_gram435_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2859543438182a054a1a2512180215053a851a850a884a1a081)) = box17503_1_gram437_run0 := by decide +kernel

private def box17503_1_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram437_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2859543438182a054a1))).map Grid.toRows)
private def box17503_1_gram437_run8 : Option (Grid 11) := box17503_1_gram437_run8Rows.map Grid.ofRows
private theorem box17503_1_gram437_run8_eq : (box17503_1_gram437_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a2859543438182a054a1)) = box17503_1_gram437_run8 := by decide +kernel

private def box17503_1_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram437_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_1_gram437_run16 : Option (Grid 11) := box17503_1_gram437_run16Rows.map Grid.ofRows
private theorem box17503_1_gram437_run16_eq : (box17503_1_gram437_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_1_gram437_run16 := by decide +kernel

private theorem box17503_1_gram437_run : box17503_1_gram435_right.bind (run row17503Orientation.signs 17 0x809490a2905292a1a2859543438182a054a1a2512180215053a851a850a884a1a081) = box17503_1_gram437_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a2859543438182a054a1a2512180215053a851a850a884a1a081 box17503_1_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a2859543438182a054a1 box17503_1_gram437_run8_eq (box17503_1_gram437_run16_eq))

def box17503_1_gram437 : Tree 11 := .close 17 0x809490a2905292a1a2859543438182a054a1a2512180215053a851a850a884a1a081
private theorem box17503_1_gram437_checked : box17503_1_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram435_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram437_run (by decide +kernel)

def box17503_1_gram435 : Tree 11 := .split 8 0xa0419031a9819381408191a451a484a1 8 10 (-130282393000512) box17503_1_gram436 box17503_1_gram437
private theorem box17503_1_gram435_checked : box17503_1_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram431_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram435_run box17503_1_gram435_left_eq box17503_1_gram435_right_eq box17503_1_gram436_checked box17503_1_gram437_checked

def box17503_1_gram431 : Tree 11 := .split 3 0x408184a18031 1 10 (130282393000512) box17503_1_gram432 box17503_1_gram435
private theorem box17503_1_gram431_checked : box17503_1_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram430_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram431_run box17503_1_gram431_left_eq box17503_1_gram431_right_eq box17503_1_gram432_checked box17503_1_gram435_checked

private def box17503_1_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram430_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_1_gram438_run0 : Option (Grid 11) := box17503_1_gram438_run0Rows.map Grid.ofRows
private theorem box17503_1_gram438_run0_eq : (box17503_1_gram430_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_1_gram438_run0 := by decide +kernel

private theorem box17503_1_gram438_run : box17503_1_gram430_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_1_gram438_run0 :=
  box17503_1_gram438_run0_eq

private def box17503_1_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram438_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram438_left : Option (Grid 11) := box17503_1_gram438_leftRows.map Grid.ofRows
private theorem box17503_1_gram438_left_eq : splitChild? row17503Orientation.signs box17503_1_gram438_run0 0 0 1 10 (130282393000512) false = box17503_1_gram438_left := by decide +kernel

private def box17503_1_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram438_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram438_right : Option (Grid 11) := box17503_1_gram438_rightRows.map Grid.ofRows
private theorem box17503_1_gram438_right_eq : splitChild? row17503Orientation.signs box17503_1_gram438_run0 0 0 1 10 (130282393000512) true = box17503_1_gram438_right := by decide +kernel

private def box17503_1_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram438_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_1_gram439_run0 : Option (Grid 11) := box17503_1_gram439_run0Rows.map Grid.ofRows
private theorem box17503_1_gram439_run0_eq : (box17503_1_gram438_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_1_gram439_run0 := by decide +kernel

private theorem box17503_1_gram439_run : box17503_1_gram438_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_1_gram439_run0 :=
  box17503_1_gram439_run0_eq

private def box17503_1_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram439_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram439_left : Option (Grid 11) := box17503_1_gram439_leftRows.map Grid.ofRows
private theorem box17503_1_gram439_left_eq : splitChild? row17503Orientation.signs box17503_1_gram439_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram439_left := by decide +kernel

private def box17503_1_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram439_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram439_right : Option (Grid 11) := box17503_1_gram439_rightRows.map Grid.ofRows
private theorem box17503_1_gram439_right_eq : splitChild? row17503Orientation.signs box17503_1_gram439_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram439_right := by decide +kernel

private def box17503_1_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram439_left.bind (run row17503Orientation.signs 8 0x504354a1438153a891a851a882a5a28584a1a381))).map Grid.toRows)
private def box17503_1_gram440_run0 : Option (Grid 11) := box17503_1_gram440_run0Rows.map Grid.ofRows
private theorem box17503_1_gram440_run0_eq : (box17503_1_gram439_left.bind (run row17503Orientation.signs 8 0x504354a1438153a891a851a882a5a28584a1a381)) = box17503_1_gram440_run0 := by decide +kernel

private def box17503_1_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram440_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_1_gram440_run8 : Option (Grid 11) := box17503_1_gram440_run8Rows.map Grid.ofRows
private theorem box17503_1_gram440_run8_eq : (box17503_1_gram440_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_1_gram440_run8 := by decide +kernel

private theorem box17503_1_gram440_run : box17503_1_gram439_left.bind (run row17503Orientation.signs 10 0x504354a1438153a891a851a882a5a28584a1a381) = box17503_1_gram440_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a1438153a891a851a882a5a28584a1a381 box17503_1_gram440_run0_eq (box17503_1_gram440_run8_eq)

private def box17503_1_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram440_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram440_left : Option (Grid 11) := box17503_1_gram440_leftRows.map Grid.ofRows
private theorem box17503_1_gram440_left_eq : splitChild? row17503Orientation.signs box17503_1_gram440_run8 0 0 1 8 (132432779278012) false = box17503_1_gram440_left := by decide +kernel

private def box17503_1_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram440_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram440_right : Option (Grid 11) := box17503_1_gram440_rightRows.map Grid.ofRows
private theorem box17503_1_gram440_right_eq : splitChild? row17503Orientation.signs box17503_1_gram440_run8 0 0 1 8 (132432779278012) true = box17503_1_gram440_right := by decide +kernel

private def box17503_1_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram440_left.bind (run row17503Orientation.signs 8 0x321032a8219882a77296927692a172a1a2518231218051a887a397a187a1a981a3818031))).map Grid.toRows)
private def box17503_1_gram441_run0 : Option (Grid 11) := box17503_1_gram441_run0Rows.map Grid.ofRows
private theorem box17503_1_gram441_run0_eq : (box17503_1_gram440_left.bind (run row17503Orientation.signs 8 0x321032a8219882a77296927692a172a1a2518231218051a887a397a187a1a981a3818031)) = box17503_1_gram441_run0 := by decide +kernel

private def box17503_1_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram441_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a77296927692a172a1a2518231))).map Grid.toRows)
private def box17503_1_gram441_run8 : Option (Grid 11) := box17503_1_gram441_run8Rows.map Grid.ofRows
private theorem box17503_1_gram441_run8_eq : (box17503_1_gram441_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a77296927692a172a1a2518231)) = box17503_1_gram441_run8 := by decide +kernel

private def box17503_1_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram441_run8.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_1_gram441_run16 : Option (Grid 11) := box17503_1_gram441_run16Rows.map Grid.ofRows
private theorem box17503_1_gram441_run16_eq : (box17503_1_gram441_run8.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_1_gram441_run16 := by decide +kernel

private theorem box17503_1_gram441_run : box17503_1_gram440_left.bind (run row17503Orientation.signs 18 0x321032a8219882a77296927692a172a1a2518231218051a887a397a187a1a981a3818031) = box17503_1_gram441_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a8219882a77296927692a172a1a2518231218051a887a397a187a1a981a3818031 box17503_1_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a8219882a77296927692a172a1a2518231 box17503_1_gram441_run8_eq (box17503_1_gram441_run16_eq))

def box17503_1_gram441 : Tree 11 := .close 18 0x321032a8219882a77296927692a172a1a2518231218051a887a397a187a1a981a3818031
private theorem box17503_1_gram441_checked : box17503_1_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram440_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram441_run (by decide +kernel)

private def box17503_1_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram440_right.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram442_run0 : Option (Grid 11) := box17503_1_gram442_run0Rows.map Grid.ofRows
private theorem box17503_1_gram442_run0_eq : (box17503_1_gram440_right.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183954387a184a1a38193814381a0818031)) = box17503_1_gram442_run0 := by decide +kernel

private def box17503_1_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram442_run0.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183))).map Grid.toRows)
private def box17503_1_gram442_run8 : Option (Grid 11) := box17503_1_gram442_run8Rows.map Grid.ofRows
private theorem box17503_1_gram442_run8_eq : (box17503_1_gram442_run0.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183)) = box17503_1_gram442_run8 := by decide +kernel

private def box17503_1_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram442_run8.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a941))).map Grid.toRows)
private def box17503_1_gram442_run16 : Option (Grid 11) := box17503_1_gram442_run16Rows.map Grid.ofRows
private theorem box17503_1_gram442_run16_eq : (box17503_1_gram442_run8.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a941)) = box17503_1_gram442_run16 := by decide +kernel

private def box17503_1_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram442_run16.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a1))).map Grid.toRows)
private def box17503_1_gram442_run24 : Option (Grid 11) := box17503_1_gram442_run24Rows.map Grid.ofRows
private theorem box17503_1_gram442_run24_eq : (box17503_1_gram442_run16.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a1)) = box17503_1_gram442_run24 := by decide +kernel

private def box17503_1_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram442_run24.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941))).map Grid.toRows)
private def box17503_1_gram442_run32 : Option (Grid 11) := box17503_1_gram442_run32Rows.map Grid.ofRows
private theorem box17503_1_gram442_run32_eq : (box17503_1_gram442_run24.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941)) = box17503_1_gram442_run32 := by decide +kernel

private def box17503_1_gram442_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram442_run32.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183))).map Grid.toRows)
private def box17503_1_gram442_run40 : Option (Grid 11) := box17503_1_gram442_run40Rows.map Grid.ofRows
private theorem box17503_1_gram442_run40_eq : (box17503_1_gram442_run32.bind (run row17503Orientation.signs 8 0x21a7a29721977296927697a491a47183)) = box17503_1_gram442_run40 := by decide +kernel

private theorem box17503_1_gram442_run : box17503_1_gram440_right.bind (run row17503Orientation.signs 48 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183954387a184a1a38193814381a0818031) = box17503_1_gram442_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183954387a184a1a38193814381a0818031 box17503_1_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183 box17503_1_gram442_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a941 box17503_1_gram442_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a1 box17503_1_gram442_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941 box17503_1_gram442_run32_eq (box17503_1_gram442_run40_eq)))))

def box17503_1_gram442 : Tree 11 := .close 48 0x21a7a29721977296927697a491a47183976287a174a192a1a271a2517251a941215091a851987296a98571a4954397a175a174a154a192a1938143817451a94175a853a891a851a850a8519891847183954387a184a1a38193814381a0818031
private theorem box17503_1_gram442_checked : box17503_1_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram440_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram442_run (by decide +kernel)

def box17503_1_gram440 : Tree 11 := .split 10 0x504354a1438153a891a851a882a5a28584a1a381 1 8 (132432779278012) box17503_1_gram441 box17503_1_gram442
private theorem box17503_1_gram440_checked : box17503_1_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram439_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram440_run box17503_1_gram440_left_eq box17503_1_gram440_right_eq box17503_1_gram441_checked box17503_1_gram442_checked

private def box17503_1_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram439_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_1_gram443_run0 : Option (Grid 11) := box17503_1_gram443_run0Rows.map Grid.ofRows
private theorem box17503_1_gram443_run0_eq : (box17503_1_gram439_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_1_gram443_run0 := by decide +kernel

private theorem box17503_1_gram443_run : box17503_1_gram439_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_1_gram443_run0 :=
  box17503_1_gram443_run0_eq

private def box17503_1_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram443_run0 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram443_left : Option (Grid 11) := box17503_1_gram443_leftRows.map Grid.ofRows
private theorem box17503_1_gram443_left_eq : splitChild? row17503Orientation.signs box17503_1_gram443_run0 0 0 1 8 (132432779278012) false = box17503_1_gram443_left := by decide +kernel

private def box17503_1_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram443_run0 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram443_right : Option (Grid 11) := box17503_1_gram443_rightRows.map Grid.ofRows
private theorem box17503_1_gram443_right_eq : splitChild? row17503Orientation.signs box17503_1_gram443_run0 0 0 1 8 (132432779278012) true = box17503_1_gram443_right := by decide +kernel

private def box17503_1_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram443_left.bind (run row17503Orientation.signs 8 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram444_run0 : Option (Grid 11) := box17503_1_gram444_run0Rows.map Grid.ofRows
private theorem box17503_1_gram444_run0_eq : (box17503_1_gram443_left.bind (run row17503Orientation.signs 8 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a851a850a8918487a384a1a381a0818031)) = box17503_1_gram444_run0 := by decide +kernel

private def box17503_1_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram444_run0.bind (run row17503Orientation.signs 8 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a8))).map Grid.toRows)
private def box17503_1_gram444_run8 : Option (Grid 11) := box17503_1_gram444_run8Rows.map Grid.ofRows
private theorem box17503_1_gram444_run8_eq : (box17503_1_gram444_run0.bind (run row17503Orientation.signs 8 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a8)) = box17503_1_gram444_run8 := by decide +kernel

private def box17503_1_gram444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram444_run8.bind (run row17503Orientation.signs 8 0x927672a5a2859285954397a175a154a1))).map Grid.toRows)
private def box17503_1_gram444_run16 : Option (Grid 11) := box17503_1_gram444_run16Rows.map Grid.ofRows
private theorem box17503_1_gram444_run16_eq : (box17503_1_gram444_run8.bind (run row17503Orientation.signs 8 0x927672a5a2859285954397a175a154a1)) = box17503_1_gram444_run16 := by decide +kernel

private theorem box17503_1_gram444_run : box17503_1_gram443_left.bind (run row17503Orientation.signs 24 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a851a850a8918487a384a1a381a0818031) = box17503_1_gram444_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a851a850a8918487a384a1a381a0818031 box17503_1_gram444_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a8 box17503_1_gram444_run8_eq (box17503_1_gram444_run16_eq))

def box17503_1_gram444 : Tree 11 := .close 24 0x927672a5a2859285954397a175a154a1a98197819381438182a0a25075a853a851a850a8918487a384a1a381a0818031
private theorem box17503_1_gram444_checked : box17503_1_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram443_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram444_run (by decide +kernel)

private def box17503_1_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram443_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a891a851a850a887a3a981a381a0818031))).map Grid.toRows)
private def box17503_1_gram445_run0 : Option (Grid 11) := box17503_1_gram445_run0Rows.map Grid.ofRows
private theorem box17503_1_gram445_run0_eq : (box17503_1_gram443_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a891a851a850a887a3a981a381a0818031)) = box17503_1_gram445_run0 := by decide +kernel

private def box17503_1_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram445_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a8))).map Grid.toRows)
private def box17503_1_gram445_run8 : Option (Grid 11) := box17503_1_gram445_run8Rows.map Grid.ofRows
private theorem box17503_1_gram445_run8_eq : (box17503_1_gram445_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a8)) = box17503_1_gram445_run8 := by decide +kernel

private def box17503_1_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram445_run8.bind (run row17503Orientation.signs 7 0x219882a721a772969276a28597a1))).map Grid.toRows)
private def box17503_1_gram445_run16 : Option (Grid 11) := box17503_1_gram445_run16Rows.map Grid.ofRows
private theorem box17503_1_gram445_run16_eq : (box17503_1_gram445_run8.bind (run row17503Orientation.signs 7 0x219882a721a772969276a28597a1)) = box17503_1_gram445_run16 := by decide +kernel

private theorem box17503_1_gram445_run : box17503_1_gram443_right.bind (run row17503Orientation.signs 23 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a891a851a850a887a3a981a381a0818031) = box17503_1_gram445_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a891a851a850a887a3a981a381a0818031 box17503_1_gram445_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a8 box17503_1_gram445_run8_eq (box17503_1_gram445_run16_eq))

def box17503_1_gram445 : Tree 11 := .close 23 0x219882a721a772969276a28597a192a1a251725182a02180a250215075a891a851a850a887a3a981a381a0818031
private theorem box17503_1_gram445_checked : box17503_1_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram443_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram445_run (by decide +kernel)

def box17503_1_gram443 : Tree 11 := .split 1 0x91a8 1 8 (132432779278012) box17503_1_gram444 box17503_1_gram445
private theorem box17503_1_gram443_checked : box17503_1_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram439_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram443_run box17503_1_gram443_left_eq box17503_1_gram443_right_eq box17503_1_gram444_checked box17503_1_gram445_checked

def box17503_1_gram439 : Tree 11 := .split 1 0x40a1 8 10 (-130282393000512) box17503_1_gram440 box17503_1_gram443
private theorem box17503_1_gram439_checked : box17503_1_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram438_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram439_run box17503_1_gram439_left_eq box17503_1_gram439_right_eq box17503_1_gram440_checked box17503_1_gram443_checked

private def box17503_1_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram438_right.bind (run row17503Orientation.signs 8 0x504354a14381903153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_1_gram446_run0 : Option (Grid 11) := box17503_1_gram446_run0Rows.map Grid.ofRows
private theorem box17503_1_gram446_run0_eq : (box17503_1_gram438_right.bind (run row17503Orientation.signs 8 0x504354a14381903153a851a891a451a484a140a1a371)) = box17503_1_gram446_run0 := by decide +kernel

private def box17503_1_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram446_run0.bind (run row17503Orientation.signs 3 0x504354a14381))).map Grid.toRows)
private def box17503_1_gram446_run8 : Option (Grid 11) := box17503_1_gram446_run8Rows.map Grid.ofRows
private theorem box17503_1_gram446_run8_eq : (box17503_1_gram446_run0.bind (run row17503Orientation.signs 3 0x504354a14381)) = box17503_1_gram446_run8 := by decide +kernel

private theorem box17503_1_gram446_run : box17503_1_gram438_right.bind (run row17503Orientation.signs 11 0x504354a14381903153a851a891a451a484a140a1a371) = box17503_1_gram446_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a14381903153a851a891a451a484a140a1a371 box17503_1_gram446_run0_eq (box17503_1_gram446_run8_eq)

private def box17503_1_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram446_run8 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram446_left : Option (Grid 11) := box17503_1_gram446_leftRows.map Grid.ofRows
private theorem box17503_1_gram446_left_eq : splitChild? row17503Orientation.signs box17503_1_gram446_run8 0 0 8 10 (-130282393000512) false = box17503_1_gram446_left := by decide +kernel

private def box17503_1_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram446_run8 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram446_right : Option (Grid 11) := box17503_1_gram446_rightRows.map Grid.ofRows
private theorem box17503_1_gram446_right_eq : splitChild? row17503Orientation.signs box17503_1_gram446_run8 0 0 8 10 (-130282393000512) true = box17503_1_gram446_right := by decide +kernel

private def box17503_1_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram446_left.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1a381))).map Grid.toRows)
private def box17503_1_gram447_run0 : Option (Grid 11) := box17503_1_gram447_run0Rows.map Grid.ofRows
private theorem box17503_1_gram447_run0_eq : (box17503_1_gram446_left.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1a381)) = box17503_1_gram447_run0 := by decide +kernel

private def box17503_1_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram447_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a8))).map Grid.toRows)
private def box17503_1_gram447_run8 : Option (Grid 11) := box17503_1_gram447_run8Rows.map Grid.ofRows
private theorem box17503_1_gram447_run8_eq : (box17503_1_gram447_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a8)) = box17503_1_gram447_run8 := by decide +kernel

private def box17503_1_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram447_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a15198))).map Grid.toRows)
private def box17503_1_gram447_run16 : Option (Grid 11) := box17503_1_gram447_run16Rows.map Grid.ofRows
private theorem box17503_1_gram447_run16_eq : (box17503_1_gram447_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a15198)) = box17503_1_gram447_run16 := by decide +kernel

private def box17503_1_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram447_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a8))).map Grid.toRows)
private def box17503_1_gram447_run24 : Option (Grid 11) := box17503_1_gram447_run24Rows.map Grid.ofRows
private theorem box17503_1_gram447_run24_eq : (box17503_1_gram447_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927691a497a1a3717251a94191a8)) = box17503_1_gram447_run24 := by decide +kernel

private def box17503_1_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram447_run24.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_1_gram447_run32 : Option (Grid 11) := box17503_1_gram447_run32Rows.map Grid.ofRows
private theorem box17503_1_gram447_run32_eq : (box17503_1_gram447_run24.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_1_gram447_run32 := by decide +kernel

private theorem box17503_1_gram447_run : box17503_1_gram446_left.bind (run row17503Orientation.signs 34 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1a381) = box17503_1_gram447_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1a381 box17503_1_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a8 box17503_1_gram447_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a15198 box17503_1_gram447_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927691a497a1a3717251a94191a8 box17503_1_gram447_run24_eq (box17503_1_gram447_run32_eq))))

def box17503_1_gram447 : Tree 11 := .close 34 0x321032a921a9927691a497a1a3717251a94191a85198a9857183954387a175a154a1519871a4954374a154a19381438175a853a891a851a8a2857483718387a184a1a381
private theorem box17503_1_gram447_checked : box17503_1_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram446_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram447_run (by decide +kernel)

private def box17503_1_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram446_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381))).map Grid.toRows)
private def box17503_1_gram448_run0 : Option (Grid 11) := box17503_1_gram448_run0Rows.map Grid.ofRows
private theorem box17503_1_gram448_run0_eq : (box17503_1_gram446_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381)) = box17503_1_gram448_run0 := by decide +kernel

private theorem box17503_1_gram448_run : box17503_1_gram446_right.bind (run row17503Orientation.signs 5 0x54a153a891a851a8a381) = box17503_1_gram448_run0 :=
  box17503_1_gram448_run0_eq

private def box17503_1_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram448_run0 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram448_left : Option (Grid 11) := box17503_1_gram448_leftRows.map Grid.ofRows
private theorem box17503_1_gram448_left_eq : splitChild? row17503Orientation.signs box17503_1_gram448_run0 0 0 1 8 (132432779278012) false = box17503_1_gram448_left := by decide +kernel

private def box17503_1_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram448_run0 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram448_right : Option (Grid 11) := box17503_1_gram448_rightRows.map Grid.ofRows
private theorem box17503_1_gram448_right_eq : splitChild? row17503Orientation.signs box17503_1_gram448_run0 0 0 1 8 (132432779278012) true = box17503_1_gram448_right := by decide +kernel

private def box17503_1_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram448_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285a94395439381438182a02180a250215051a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_1_gram449_run0 : Option (Grid 11) := box17503_1_gram449_run0Rows.map Grid.ofRows
private theorem box17503_1_gram449_run0_eq : (box17503_1_gram448_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285a94395439381438182a02180a250215051a850a884a1a981a381a0818031)) = box17503_1_gram449_run0 := by decide +kernel

private def box17503_1_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram449_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285a94395439381438182a02180a250))).map Grid.toRows)
private def box17503_1_gram449_run8 : Option (Grid 11) := box17503_1_gram449_run8Rows.map Grid.ofRows
private theorem box17503_1_gram449_run8_eq : (box17503_1_gram449_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285a94395439381438182a02180a250)) = box17503_1_gram449_run8 := by decide +kernel

private def box17503_1_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram449_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a985))).map Grid.toRows)
private def box17503_1_gram449_run16 : Option (Grid 11) := box17503_1_gram449_run16Rows.map Grid.ofRows
private theorem box17503_1_gram449_run16_eq : (box17503_1_gram449_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a985)) = box17503_1_gram449_run16 := by decide +kernel

private theorem box17503_1_gram449_run : box17503_1_gram448_left.bind (run row17503Orientation.signs 20 0x321032a921a9a985a285a94395439381438182a02180a250215051a850a884a1a981a381a0818031) = box17503_1_gram449_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a985a285a94395439381438182a02180a250215051a850a884a1a981a381a0818031 box17503_1_gram449_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a985a285a94395439381438182a02180a250 box17503_1_gram449_run8_eq (box17503_1_gram449_run16_eq))

def box17503_1_gram449 : Tree 11 := .close 20 0x321032a921a9a985a285a94395439381438182a02180a250215051a850a884a1a981a381a0818031
private theorem box17503_1_gram449_checked : box17503_1_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram448_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram449_run (by decide +kernel)

private def box17503_1_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram448_right.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a98574837183954387a184a193814381a0818031))).map Grid.toRows)
private def box17503_1_gram450_run0 : Option (Grid 11) := box17503_1_gram450_run0Rows.map Grid.ofRows
private theorem box17503_1_gram450_run0_eq : (box17503_1_gram448_right.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a98574837183954387a184a193814381a0818031)) = box17503_1_gram450_run0 := by decide +kernel

private def box17503_1_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram450_run0.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a9857483))).map Grid.toRows)
private def box17503_1_gram450_run8 : Option (Grid 11) := box17503_1_gram450_run8Rows.map Grid.ofRows
private theorem box17503_1_gram450_run8_eq : (box17503_1_gram450_run0.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a9857483)) = box17503_1_gram450_run8 := by decide +kernel

private def box17503_1_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram450_run8.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251))).map Grid.toRows)
private def box17503_1_gram450_run16 : Option (Grid 11) := box17503_1_gram450_run16Rows.map Grid.ofRows
private theorem box17503_1_gram450_run16_eq : (box17503_1_gram450_run8.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251)) = box17503_1_gram450_run16 := by decide +kernel

private def box17503_1_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram450_run16.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4))).map Grid.toRows)
private def box17503_1_gram450_run24 : Option (Grid 11) := box17503_1_gram450_run24Rows.map Grid.ofRows
private theorem box17503_1_gram450_run24_eq : (box17503_1_gram450_run16.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4)) = box17503_1_gram450_run24 := by decide +kernel

private def box17503_1_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram450_run24.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941))).map Grid.toRows)
private def box17503_1_gram450_run32 : Option (Grid 11) := box17503_1_gram450_run32Rows.map Grid.ofRows
private theorem box17503_1_gram450_run32_eq : (box17503_1_gram450_run24.bind (run row17503Orientation.signs 8 0x709370929762905292a170a193819081a271a2517251a051a941)) = box17503_1_gram450_run32 := by decide +kernel

private def box17503_1_gram450_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram450_run32.bind (run row17503Orientation.signs 5 0x709370929762905292a1))).map Grid.toRows)
private def box17503_1_gram450_run40 : Option (Grid 11) := box17503_1_gram450_run40Rows.map Grid.ofRows
private theorem box17503_1_gram450_run40_eq : (box17503_1_gram450_run32.bind (run row17503Orientation.signs 5 0x709370929762905292a1)) = box17503_1_gram450_run40 := by decide +kernel

private theorem box17503_1_gram450_run : box17503_1_gram448_right.bind (run row17503Orientation.signs 45 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a98574837183954387a184a193814381a0818031) = box17503_1_gram450_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a98574837183954387a184a193814381a0818031 box17503_1_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a9857483 box17503_1_gram450_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251 box17503_1_gram450_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4 box17503_1_gram450_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x709370929762905292a170a193819081a271a2517251a051a941 box17503_1_gram450_run32_eq (box17503_1_gram450_run40_eq)))))

def box17503_1_gram450 : Tree 11 := .close 45 0x709370929762905292a170a193819081a271a2517251a051a941215091a851987296a98597a491a471a4954375a174a154a192a193814381a251a941215091a851a850a85198a98574837183954387a184a193814381a0818031
private theorem box17503_1_gram450_checked : box17503_1_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram448_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram450_run (by decide +kernel)

def box17503_1_gram448 : Tree 11 := .split 5 0x54a153a891a851a8a381 1 8 (132432779278012) box17503_1_gram449 box17503_1_gram450
private theorem box17503_1_gram448_checked : box17503_1_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram446_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram448_run box17503_1_gram448_left_eq box17503_1_gram448_right_eq box17503_1_gram449_checked box17503_1_gram450_checked

def box17503_1_gram446 : Tree 11 := .split 11 0x504354a14381903153a851a891a451a484a140a1a371 8 10 (-130282393000512) box17503_1_gram447 box17503_1_gram448
private theorem box17503_1_gram446_checked : box17503_1_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram438_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram446_run box17503_1_gram446_left_eq box17503_1_gram446_right_eq box17503_1_gram447_checked box17503_1_gram448_checked

def box17503_1_gram438 : Tree 11 := .split 1 0x9381 1 10 (130282393000512) box17503_1_gram439 box17503_1_gram446
private theorem box17503_1_gram438_checked : box17503_1_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram438_run box17503_1_gram438_left_eq box17503_1_gram438_right_eq box17503_1_gram439_checked box17503_1_gram446_checked

def box17503_1_gram430 : Tree 11 := .split 1 0x82a5 1 8 (119903842321146) box17503_1_gram431 box17503_1_gram438
private theorem box17503_1_gram430_checked : box17503_1_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram429_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram430_run box17503_1_gram430_left_eq box17503_1_gram430_right_eq box17503_1_gram431_checked box17503_1_gram438_checked

private theorem box17503_1_gram451_run : box17503_1_gram429_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram429_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram429_right

private def box17503_1_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram429_right 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram451_left : Option (Grid 11) := box17503_1_gram451_leftRows.map Grid.ofRows
private theorem box17503_1_gram451_left_eq : splitChild? row17503Orientation.signs box17503_1_gram429_right 0 0 1 8 (119903842321146) false = box17503_1_gram451_left := by decide +kernel

private def box17503_1_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram429_right 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram451_right : Option (Grid 11) := box17503_1_gram451_rightRows.map Grid.ofRows
private theorem box17503_1_gram451_right_eq : splitChild? row17503Orientation.signs box17503_1_gram429_right 0 0 1 8 (119903842321146) true = box17503_1_gram451_right := by decide +kernel

private def box17503_1_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram451_left.bind (run row17503Orientation.signs 5 0xa0814081a083a3818031))).map Grid.toRows)
private def box17503_1_gram452_run0 : Option (Grid 11) := box17503_1_gram452_run0Rows.map Grid.ofRows
private theorem box17503_1_gram452_run0_eq : (box17503_1_gram451_left.bind (run row17503Orientation.signs 5 0xa0814081a083a3818031)) = box17503_1_gram452_run0 := by decide +kernel

private theorem box17503_1_gram452_run : box17503_1_gram451_left.bind (run row17503Orientation.signs 5 0xa0814081a083a3818031) = box17503_1_gram452_run0 :=
  box17503_1_gram452_run0_eq

private def box17503_1_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram452_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram452_left : Option (Grid 11) := box17503_1_gram452_leftRows.map Grid.ofRows
private theorem box17503_1_gram452_left_eq : splitChild? row17503Orientation.signs box17503_1_gram452_run0 0 0 1 10 (130282393000512) false = box17503_1_gram452_left := by decide +kernel

private def box17503_1_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram452_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram452_right : Option (Grid 11) := box17503_1_gram452_rightRows.map Grid.ofRows
private theorem box17503_1_gram452_right_eq : splitChild? row17503Orientation.signs box17503_1_gram452_run0 0 0 1 10 (130282393000512) true = box17503_1_gram452_right := by decide +kernel

private def box17503_1_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram452_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481408184a075a851a887a3a381a081a371))).map Grid.toRows)
private def box17503_1_gram453_run0 : Option (Grid 11) := box17503_1_gram453_run0Rows.map Grid.ofRows
private theorem box17503_1_gram453_run0_eq : (box17503_1_gram452_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481408184a075a851a887a3a381a081a371)) = box17503_1_gram453_run0 := by decide +kernel

private def box17503_1_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram453_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481))).map Grid.toRows)
private def box17503_1_gram453_run8 : Option (Grid 11) := box17503_1_gram453_run8Rows.map Grid.ofRows
private theorem box17503_1_gram453_run8_eq : (box17503_1_gram453_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481)) = box17503_1_gram453_run8 := by decide +kernel

private def box17503_1_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram453_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271))).map Grid.toRows)
private def box17503_1_gram453_run16 : Option (Grid 11) := box17503_1_gram453_run16Rows.map Grid.ofRows
private theorem box17503_1_gram453_run16_eq : (box17503_1_gram453_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271)) = box17503_1_gram453_run16 := by decide +kernel

private def box17503_1_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram453_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a1978193814381))).map Grid.toRows)
private def box17503_1_gram453_run24 : Option (Grid 11) := box17503_1_gram453_run24Rows.map Grid.ofRows
private theorem box17503_1_gram453_run24_eq : (box17503_1_gram453_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592857285954375a154a1978193814381)) = box17503_1_gram453_run24 := by decide +kernel

private def box17503_1_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram453_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_1_gram453_run32 : Option (Grid 11) := box17503_1_gram453_run32Rows.map Grid.ofRows
private theorem box17503_1_gram453_run32_eq : (box17503_1_gram453_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_1_gram453_run32 := by decide +kernel

private theorem box17503_1_gram453_run : box17503_1_gram452_left.bind (run row17503Orientation.signs 37 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481408184a075a851a887a3a381a081a371) = box17503_1_gram453_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481408184a075a851a887a3a381a081a371 box17503_1_gram453_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481 box17503_1_gram453_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271 box17503_1_gram453_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28592857285954375a154a1978193814381 box17503_1_gram453_run24_eq (box17503_1_gram453_run32_eq))))

def box17503_1_gram453 : Tree 11 := .close 37 0x21a7219772969276a28592857285954375a154a197819381438184a082a053a8a28591844081a3718271725184a0518771a487a175a174a17481408184a075a851a887a3a381a081a371
private theorem box17503_1_gram453_checked : box17503_1_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram452_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram453_run (by decide +kernel)

private def box17503_1_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram452_right.bind (run row17503Orientation.signs 3 0x408184a0a041))).map Grid.toRows)
private def box17503_1_gram454_run0 : Option (Grid 11) := box17503_1_gram454_run0Rows.map Grid.ofRows
private theorem box17503_1_gram454_run0_eq : (box17503_1_gram452_right.bind (run row17503Orientation.signs 3 0x408184a0a041)) = box17503_1_gram454_run0 := by decide +kernel

private theorem box17503_1_gram454_run : box17503_1_gram452_right.bind (run row17503Orientation.signs 3 0x408184a0a041) = box17503_1_gram454_run0 :=
  box17503_1_gram454_run0_eq

private def box17503_1_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram454_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram454_left : Option (Grid 11) := box17503_1_gram454_leftRows.map Grid.ofRows
private theorem box17503_1_gram454_left_eq : splitChild? row17503Orientation.signs box17503_1_gram454_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram454_left := by decide +kernel

private def box17503_1_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram454_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram454_right : Option (Grid 11) := box17503_1_gram454_rightRows.map Grid.ofRows
private theorem box17503_1_gram454_right_eq : splitChild? row17503Orientation.signs box17503_1_gram454_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram454_right := by decide +kernel

private def box17503_1_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram454_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a853a851a850a882a5918487a3a38184a0))).map Grid.toRows)
private def box17503_1_gram455_run0 : Option (Grid 11) := box17503_1_gram455_run0Rows.map Grid.ofRows
private theorem box17503_1_gram455_run0_eq : (box17503_1_gram454_left.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a853a851a850a882a5918487a3a38184a0)) = box17503_1_gram455_run0 := by decide +kernel

private def box17503_1_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram455_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a8))).map Grid.toRows)
private def box17503_1_gram455_run8 : Option (Grid 11) := box17503_1_gram455_run8Rows.map Grid.ofRows
private theorem box17503_1_gram455_run8_eq : (box17503_1_gram455_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a8)) = box17503_1_gram455_run8 := by decide +kernel

private def box17503_1_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram455_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28591a4978182a0a985954387a1))).map Grid.toRows)
private def box17503_1_gram455_run16 : Option (Grid 11) := box17503_1_gram455_run16Rows.map Grid.ofRows
private theorem box17503_1_gram455_run16_eq : (box17503_1_gram455_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28591a4978182a0a985954387a1)) = box17503_1_gram455_run16 := by decide +kernel

private def box17503_1_gram455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram455_run16.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_1_gram455_run24 : Option (Grid 11) := box17503_1_gram455_run24Rows.map Grid.ofRows
private theorem box17503_1_gram455_run24_eq : (box17503_1_gram455_run16.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_1_gram455_run24 := by decide +kernel

private theorem box17503_1_gram455_run : box17503_1_gram454_left.bind (run row17503Orientation.signs 28 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a853a851a850a882a5918487a3a38184a0) = box17503_1_gram455_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a853a851a850a882a5918487a3a38184a0 box17503_1_gram455_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a8 box17503_1_gram455_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a8927672a5a28591a4978182a0a985954387a1 box17503_1_gram455_run16_eq (box17503_1_gram455_run24_eq)))

def box17503_1_gram455 : Tree 11 := .close 28 0x312021a932a8927672a5a28591a4978182a0a985954387a175a154a1a98193814381a251215075a853a851a850a882a5918487a3a38184a0
private theorem box17503_1_gram455_checked : box17503_1_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram454_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram455_run (by decide +kernel)

private def box17503_1_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram454_right.bind (run row17503Orientation.signs 8 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a251215075a853a851a850a887a3a381a08184a0))).map Grid.toRows)
private def box17503_1_gram456_run0 : Option (Grid 11) := box17503_1_gram456_run0Rows.map Grid.ofRows
private theorem box17503_1_gram456_run0_eq : (box17503_1_gram454_right.bind (run row17503Orientation.signs 8 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a251215075a853a851a850a887a3a381a08184a0)) = box17503_1_gram456_run0 := by decide +kernel

private def box17503_1_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram456_run0.bind (run row17503Orientation.signs 8 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a2512150))).map Grid.toRows)
private def box17503_1_gram456_run8 : Option (Grid 11) := box17503_1_gram456_run8Rows.map Grid.ofRows
private theorem box17503_1_gram456_run8_eq : (box17503_1_gram456_run0.bind (run row17503Orientation.signs 8 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a2512150)) = box17503_1_gram456_run8 := by decide +kernel

private def box17503_1_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram456_run8.bind (run row17503Orientation.signs 8 0x9276928572859543978193814381873184a082a0))).map Grid.toRows)
private def box17503_1_gram456_run16 : Option (Grid 11) := box17503_1_gram456_run16Rows.map Grid.ofRows
private theorem box17503_1_gram456_run16_eq : (box17503_1_gram456_run8.bind (run row17503Orientation.signs 8 0x9276928572859543978193814381873184a082a0)) = box17503_1_gram456_run16 := by decide +kernel

private def box17503_1_gram456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram456_run16.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_1_gram456_run24 : Option (Grid 11) := box17503_1_gram456_run24Rows.map Grid.ofRows
private theorem box17503_1_gram456_run24_eq : (box17503_1_gram456_run16.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_1_gram456_run24 := by decide +kernel

private theorem box17503_1_gram456_run : box17503_1_gram454_right.bind (run row17503Orientation.signs 26 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a251215075a853a851a850a887a3a381a08184a0) = box17503_1_gram456_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a251215075a853a851a850a887a3a381a08184a0 box17503_1_gram456_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a2512150 box17503_1_gram456_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276928572859543978193814381873184a082a0 box17503_1_gram456_run16_eq (box17503_1_gram456_run24_eq)))

def box17503_1_gram456 : Tree 11 := .close 26 0x9276928572859543978193814381873184a082a09184718387a175a154a14081a251215075a853a851a850a887a3a381a08184a0
private theorem box17503_1_gram456_checked : box17503_1_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram454_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram456_run (by decide +kernel)

def box17503_1_gram454 : Tree 11 := .split 3 0x408184a0a041 8 10 (-104364364575780) box17503_1_gram455 box17503_1_gram456
private theorem box17503_1_gram454_checked : box17503_1_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram452_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram454_run box17503_1_gram454_left_eq box17503_1_gram454_right_eq box17503_1_gram455_checked box17503_1_gram456_checked

def box17503_1_gram452 : Tree 11 := .split 5 0xa0814081a083a3818031 1 10 (130282393000512) box17503_1_gram453 box17503_1_gram454
private theorem box17503_1_gram452_checked : box17503_1_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram451_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram452_run box17503_1_gram452_left_eq box17503_1_gram452_right_eq box17503_1_gram453_checked box17503_1_gram454_checked

private def box17503_1_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram451_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram457_run0 : Option (Grid 11) := box17503_1_gram457_run0Rows.map Grid.ofRows
private theorem box17503_1_gram457_run0_eq : (box17503_1_gram451_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram457_run0 := by decide +kernel

private theorem box17503_1_gram457_run : box17503_1_gram451_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram457_run0 :=
  box17503_1_gram457_run0_eq

private def box17503_1_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram457_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram457_left : Option (Grid 11) := box17503_1_gram457_leftRows.map Grid.ofRows
private theorem box17503_1_gram457_left_eq : splitChild? row17503Orientation.signs box17503_1_gram457_run0 0 0 1 10 (130282393000512) false = box17503_1_gram457_left := by decide +kernel

private def box17503_1_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram457_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram457_right : Option (Grid 11) := box17503_1_gram457_rightRows.map Grid.ofRows
private theorem box17503_1_gram457_right_eq : splitChild? row17503Orientation.signs box17503_1_gram457_run0 0 0 1 10 (130282393000512) true = box17503_1_gram457_right := by decide +kernel

private def box17503_1_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram457_left.bind (run row17503Orientation.signs 5 0x4381a03184a1a381a371))).map Grid.toRows)
private def box17503_1_gram458_run0 : Option (Grid 11) := box17503_1_gram458_run0Rows.map Grid.ofRows
private theorem box17503_1_gram458_run0_eq : (box17503_1_gram457_left.bind (run row17503Orientation.signs 5 0x4381a03184a1a381a371)) = box17503_1_gram458_run0 := by decide +kernel

private theorem box17503_1_gram458_run : box17503_1_gram457_left.bind (run row17503Orientation.signs 5 0x4381a03184a1a381a371) = box17503_1_gram458_run0 :=
  box17503_1_gram458_run0_eq

private def box17503_1_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram458_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram458_left : Option (Grid 11) := box17503_1_gram458_leftRows.map Grid.ofRows
private theorem box17503_1_gram458_left_eq : splitChild? row17503Orientation.signs box17503_1_gram458_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram458_left := by decide +kernel

private def box17503_1_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram458_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram458_right : Option (Grid 11) := box17503_1_gram458_rightRows.map Grid.ofRows
private theorem box17503_1_gram458_right_eq : splitChild? row17503Orientation.signs box17503_1_gram458_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram458_right := by decide +kernel

private def box17503_1_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram458_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a251215075a853a891a851a850a884a1a981a081))).map Grid.toRows)
private def box17503_1_gram459_run0 : Option (Grid 11) := box17503_1_gram459_run0Rows.map Grid.ofRows
private theorem box17503_1_gram459_run0_eq : (box17503_1_gram458_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a251215075a853a891a851a850a884a1a981a081)) = box17503_1_gram459_run0 := by decide +kernel

private def box17503_1_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram459_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a2512150))).map Grid.toRows)
private def box17503_1_gram459_run8 : Option (Grid 11) := box17503_1_gram459_run8Rows.map Grid.ofRows
private theorem box17503_1_gram459_run8_eq : (box17503_1_gram459_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a2512150)) = box17503_1_gram459_run8 := by decide +kernel

private def box17503_1_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram459_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a5))).map Grid.toRows)
private def box17503_1_gram459_run16 : Option (Grid 11) := box17503_1_gram459_run16Rows.map Grid.ofRows
private theorem box17503_1_gram459_run16_eq : (box17503_1_gram459_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a5)) = box17503_1_gram459_run16 := by decide +kernel

private def box17503_1_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram459_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a0))).map Grid.toRows)
private def box17503_1_gram459_run24 : Option (Grid 11) := box17503_1_gram459_run24Rows.map Grid.ofRows
private theorem box17503_1_gram459_run24_eq : (box17503_1_gram459_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a172a19781873182a0)) = box17503_1_gram459_run24 := by decide +kernel

private def box17503_1_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram459_run24.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_1_gram459_run32 : Option (Grid 11) := box17503_1_gram459_run32Rows.map Grid.ofRows
private theorem box17503_1_gram459_run32_eq : (box17503_1_gram459_run24.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_1_gram459_run32 := by decide +kernel

private theorem box17503_1_gram459_run : box17503_1_gram458_left.bind (run row17503Orientation.signs 35 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a251215075a853a891a851a850a884a1a981a081) = box17503_1_gram459_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a251215075a853a891a851a850a884a1a981a081 box17503_1_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a2512150 box17503_1_gram459_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a5 box17503_1_gram459_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285976292a172a19781873182a0 box17503_1_gram459_run24_eq (box17503_1_gram459_run32_eq))))

def box17503_1_gram459 : Tree 11 := .close 35 0x21a7219772969276a285976292a172a19781873182a02180213032a8a28587a182a0321087a582a571a4745375a154a14381a251215075a853a891a851a850a884a1a981a081
private theorem box17503_1_gram459_checked : box17503_1_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram458_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram459_run (by decide +kernel)

private def box17503_1_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram458_right.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a853a851a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram460_run0 : Option (Grid 11) := box17503_1_gram460_run0Rows.map Grid.ofRows
private theorem box17503_1_gram460_run0_eq : (box17503_1_gram458_right.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a853a851a850a8918487a384a1a381a081)) = box17503_1_gram460_run0 := by decide +kernel

private def box17503_1_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram460_run0.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a8))).map Grid.toRows)
private def box17503_1_gram460_run8 : Option (Grid 11) := box17503_1_gram460_run8Rows.map Grid.ofRows
private theorem box17503_1_gram460_run8_eq : (box17503_1_gram460_run0.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a8)) = box17503_1_gram460_run8 := by decide +kernel

private def box17503_1_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram460_run8.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a474539543))).map Grid.toRows)
private def box17503_1_gram460_run16 : Option (Grid 11) := box17503_1_gram460_run16Rows.map Grid.ofRows
private theorem box17503_1_gram460_run16_eq : (box17503_1_gram460_run8.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a474539543)) = box17503_1_gram460_run16 := by decide +kernel

private def box17503_1_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram460_run16.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a28592857285))).map Grid.toRows)
private def box17503_1_gram460_run24 : Option (Grid 11) := box17503_1_gram460_run24Rows.map Grid.ofRows
private theorem box17503_1_gram460_run24_eq : (box17503_1_gram460_run16.bind (run row17503Orientation.signs 8 0x91a2a942a93242a12130321021a932a842989276a28592857285)) = box17503_1_gram460_run24 := by decide +kernel

private def box17503_1_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram460_run24.bind (run row17503Orientation.signs 5 0x91a2a942a93242a12130))).map Grid.toRows)
private def box17503_1_gram460_run32 : Option (Grid 11) := box17503_1_gram460_run32Rows.map Grid.ofRows
private theorem box17503_1_gram460_run32_eq : (box17503_1_gram460_run24.bind (run row17503Orientation.signs 5 0x91a2a942a93242a12130)) = box17503_1_gram460_run32 := by decide +kernel

private theorem box17503_1_gram460_run : box17503_1_gram458_right.bind (run row17503Orientation.signs 37 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a853a851a850a8918487a384a1a381a081) = box17503_1_gram460_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a853a851a850a8918487a384a1a381a081 box17503_1_gram460_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a8 box17503_1_gram460_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a474539543 box17503_1_gram460_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x91a2a942a93242a12130321021a932a842989276a28592857285 box17503_1_gram460_run24_eq (box17503_1_gram460_run32_eq))))

def box17503_1_gram460 : Tree 11 := .close 37 0x91a2a942a93242a12130321021a932a842989276a2859285728575a19781a371425182a071a47453954387a175a154a1a9819381a251215075a853a851a850a8918487a384a1a381a081
private theorem box17503_1_gram460_checked : box17503_1_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram458_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram460_run (by decide +kernel)

def box17503_1_gram458 : Tree 11 := .split 5 0x4381a03184a1a381a371 8 10 (-104364364575780) box17503_1_gram459 box17503_1_gram460
private theorem box17503_1_gram458_checked : box17503_1_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram457_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram458_run box17503_1_gram458_left_eq box17503_1_gram458_right_eq box17503_1_gram459_checked box17503_1_gram460_checked

private def box17503_1_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram457_right.bind (run row17503Orientation.signs 7 0xa04193814381408191a451a484a1))).map Grid.toRows)
private def box17503_1_gram461_run0 : Option (Grid 11) := box17503_1_gram461_run0Rows.map Grid.ofRows
private theorem box17503_1_gram461_run0_eq : (box17503_1_gram457_right.bind (run row17503Orientation.signs 7 0xa04193814381408191a451a484a1)) = box17503_1_gram461_run0 := by decide +kernel

private theorem box17503_1_gram461_run : box17503_1_gram457_right.bind (run row17503Orientation.signs 7 0xa04193814381408191a451a484a1) = box17503_1_gram461_run0 :=
  box17503_1_gram461_run0_eq

private def box17503_1_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram461_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram461_left : Option (Grid 11) := box17503_1_gram461_leftRows.map Grid.ofRows
private theorem box17503_1_gram461_left_eq : splitChild? row17503Orientation.signs box17503_1_gram461_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram461_left := by decide +kernel

private def box17503_1_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram461_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram461_right : Option (Grid 11) := box17503_1_gram461_rightRows.map Grid.ofRows
private theorem box17503_1_gram461_right_eq : splitChild? row17503Orientation.signs box17503_1_gram461_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram461_right := by decide +kernel

private def box17503_1_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram461_left.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381a25175a853a891a851a882a584a1a381))).map Grid.toRows)
private def box17503_1_gram462_run0 : Option (Grid 11) := box17503_1_gram462_run0Rows.map Grid.ofRows
private theorem box17503_1_gram462_run0_eq : (box17503_1_gram461_left.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381a25175a853a891a851a882a584a1a381)) = box17503_1_gram462_run0 := by decide +kernel

private def box17503_1_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram462_run0.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381))).map Grid.toRows)
private def box17503_1_gram462_run8 : Option (Grid 11) := box17503_1_gram462_run8Rows.map Grid.ofRows
private theorem box17503_1_gram462_run8_eq : (box17503_1_gram462_run0.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381)) = box17503_1_gram462_run8 := by decide +kernel

private def box17503_1_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram462_run8.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8))).map Grid.toRows)
private def box17503_1_gram462_run16 : Option (Grid 11) := box17503_1_gram462_run16Rows.map Grid.ofRows
private theorem box17503_1_gram462_run16_eq : (box17503_1_gram462_run8.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8)) = box17503_1_gram462_run16 := by decide +kernel

private def box17503_1_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram462_run16.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a981))).map Grid.toRows)
private def box17503_1_gram462_run24 : Option (Grid 11) := box17503_1_gram462_run24Rows.map Grid.ofRows
private theorem box17503_1_gram462_run24_eq : (box17503_1_gram462_run16.bind (run row17503Orientation.signs 8 0x50212180213051208210321021a921977296927691a497a192a1a981)) = box17503_1_gram462_run24 := by decide +kernel

private def box17503_1_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram462_run24.bind (run row17503Orientation.signs 6 0x502121802130512082103210))).map Grid.toRows)
private def box17503_1_gram462_run32 : Option (Grid 11) := box17503_1_gram462_run32Rows.map Grid.ofRows
private theorem box17503_1_gram462_run32_eq : (box17503_1_gram462_run24.bind (run row17503Orientation.signs 6 0x502121802130512082103210)) = box17503_1_gram462_run32 := by decide +kernel

private theorem box17503_1_gram462_run : box17503_1_gram461_left.bind (run row17503Orientation.signs 38 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381a25175a853a891a851a882a584a1a381) = box17503_1_gram462_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381a25175a853a891a851a882a584a1a381 box17503_1_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381 box17503_1_gram462_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8 box17503_1_gram462_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x50212180213051208210321021a921977296927691a497a192a1a981 box17503_1_gram462_run24_eq (box17503_1_gram462_run32_eq))))

def box17503_1_gram462 : Tree 11 := .close 38 0x50212180213051208210321021a921977296927691a497a192a1a9817251a98591a471a4954374a1938191a8a98574539543504375a154a193814381a25175a853a891a851a882a584a1a381
private theorem box17503_1_gram462_checked : box17503_1_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram462_run (by decide +kernel)

private def box17503_1_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram461_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1a251215075a853a851a850a8a381a081))).map Grid.toRows)
private def box17503_1_gram463_run0 : Option (Grid 11) := box17503_1_gram463_run0Rows.map Grid.ofRows
private theorem box17503_1_gram463_run0_eq : (box17503_1_gram461_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1a251215075a853a851a850a8a381a081)) = box17503_1_gram463_run0 := by decide +kernel

private def box17503_1_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram463_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1))).map Grid.toRows)
private def box17503_1_gram463_run8 : Option (Grid 11) := box17503_1_gram463_run8Rows.map Grid.ofRows
private theorem box17503_1_gram463_run8_eq : (box17503_1_gram463_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1)) = box17503_1_gram463_run8 := by decide +kernel

private def box17503_1_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram463_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0))).map Grid.toRows)
private def box17503_1_gram463_run16 : Option (Grid 11) := box17503_1_gram463_run16Rows.map Grid.ofRows
private theorem box17503_1_gram463_run16_eq : (box17503_1_gram463_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0)) = box17503_1_gram463_run16 := by decide +kernel

private def box17503_1_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram463_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_1_gram463_run24 : Option (Grid 11) := box17503_1_gram463_run24Rows.map Grid.ofRows
private theorem box17503_1_gram463_run24_eq : (box17503_1_gram463_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_1_gram463_run24 := by decide +kernel

private theorem box17503_1_gram463_run : box17503_1_gram461_right.bind (run row17503Orientation.signs 29 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1a251215075a853a851a850a8a381a081) = box17503_1_gram463_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1a251215075a853a851a850a8a381a081 box17503_1_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1 box17503_1_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0 box17503_1_gram463_run16_eq (box17503_1_gram463_run24_eq)))

def box17503_1_gram463 : Tree 11 := .close 29 0x21a7219772969276a28597a4976274a192a172a1a98182a021a0a28591a482a0a9857453954375a154a1a251215075a853a851a850a8a381a081
private theorem box17503_1_gram463_checked : box17503_1_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram461_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram463_run (by decide +kernel)

def box17503_1_gram461 : Tree 11 := .split 7 0xa04193814381408191a451a484a1 8 10 (-104364364575780) box17503_1_gram462 box17503_1_gram463
private theorem box17503_1_gram461_checked : box17503_1_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram457_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram461_run box17503_1_gram461_left_eq box17503_1_gram461_right_eq box17503_1_gram462_checked box17503_1_gram463_checked

def box17503_1_gram457 : Tree 11 := .split 1 0x8031 1 10 (130282393000512) box17503_1_gram458 box17503_1_gram461
private theorem box17503_1_gram457_checked : box17503_1_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram451_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram457_run box17503_1_gram457_left_eq box17503_1_gram457_right_eq box17503_1_gram458_checked box17503_1_gram461_checked

def box17503_1_gram451 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram452 box17503_1_gram457
private theorem box17503_1_gram451_checked : box17503_1_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram451_run box17503_1_gram451_left_eq box17503_1_gram451_right_eq box17503_1_gram452_checked box17503_1_gram457_checked

def box17503_1_gram429 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-117323378788146) box17503_1_gram430 box17503_1_gram451
theorem box17503_1_gram429_checked : box17503_1_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram407_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram429_run box17503_1_gram429_left_eq box17503_1_gram429_right_eq box17503_1_gram430_checked box17503_1_gram451_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
