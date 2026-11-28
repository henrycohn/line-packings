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
private def box17503_1_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram407_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram408_run0 : Option (Grid 11) := box17503_1_gram408_run0Rows.map Grid.ofRows
private theorem box17503_1_gram408_run0_eq : (box17503_1_gram407_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram408_run0 := by decide +kernel

private theorem box17503_1_gram408_run : box17503_1_gram407_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram408_run0 :=
  box17503_1_gram408_run0_eq

private def box17503_1_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram408_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram408_left : Option (Grid 11) := box17503_1_gram408_leftRows.map Grid.ofRows
private theorem box17503_1_gram408_left_eq : splitChild? row17503Orientation.signs box17503_1_gram408_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram408_left := by decide +kernel

private def box17503_1_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram408_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram408_right : Option (Grid 11) := box17503_1_gram408_rightRows.map Grid.ofRows
private theorem box17503_1_gram408_right_eq : splitChild? row17503Orientation.signs box17503_1_gram408_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram408_right := by decide +kernel

private def box17503_1_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram408_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_1_gram409_run0 : Option (Grid 11) := box17503_1_gram409_run0Rows.map Grid.ofRows
private theorem box17503_1_gram409_run0_eq : (box17503_1_gram408_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_1_gram409_run0 := by decide +kernel

private theorem box17503_1_gram409_run : box17503_1_gram408_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_1_gram409_run0 :=
  box17503_1_gram409_run0_eq

private def box17503_1_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram409_run0 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram409_left : Option (Grid 11) := box17503_1_gram409_leftRows.map Grid.ofRows
private theorem box17503_1_gram409_left_eq : splitChild? row17503Orientation.signs box17503_1_gram409_run0 0 0 1 8 (119903842321146) false = box17503_1_gram409_left := by decide +kernel

private def box17503_1_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram409_run0 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram409_right : Option (Grid 11) := box17503_1_gram409_rightRows.map Grid.ofRows
private theorem box17503_1_gram409_right_eq : splitChild? row17503Orientation.signs box17503_1_gram409_run0 0 0 1 8 (119903842321146) true = box17503_1_gram409_right := by decide +kernel

private def box17503_1_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram409_left.bind (run row17503Orientation.signs 8 0x748184a05183a081408175a853a8a08384a1a3818031))).map Grid.toRows)
private def box17503_1_gram410_run0 : Option (Grid 11) := box17503_1_gram410_run0Rows.map Grid.ofRows
private theorem box17503_1_gram410_run0_eq : (box17503_1_gram409_left.bind (run row17503Orientation.signs 8 0x748184a05183a081408175a853a8a08384a1a3818031)) = box17503_1_gram410_run0 := by decide +kernel

private def box17503_1_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram410_run0.bind (run row17503Orientation.signs 3 0x748184a05183))).map Grid.toRows)
private def box17503_1_gram410_run8 : Option (Grid 11) := box17503_1_gram410_run8Rows.map Grid.ofRows
private theorem box17503_1_gram410_run8_eq : (box17503_1_gram410_run0.bind (run row17503Orientation.signs 3 0x748184a05183)) = box17503_1_gram410_run8 := by decide +kernel

private theorem box17503_1_gram410_run : box17503_1_gram409_left.bind (run row17503Orientation.signs 11 0x748184a05183a081408175a853a8a08384a1a3818031) = box17503_1_gram410_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x748184a05183a081408175a853a8a08384a1a3818031 box17503_1_gram410_run0_eq (box17503_1_gram410_run8_eq)

private def box17503_1_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram410_run8 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram410_left : Option (Grid 11) := box17503_1_gram410_leftRows.map Grid.ofRows
private theorem box17503_1_gram410_left_eq : splitChild? row17503Orientation.signs box17503_1_gram410_run8 0 0 1 10 (104364364575780) false = box17503_1_gram410_left := by decide +kernel

private def box17503_1_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram410_run8 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram410_right : Option (Grid 11) := box17503_1_gram410_rightRows.map Grid.ofRows
private theorem box17503_1_gram410_right_eq : splitChild? row17503Orientation.signs box17503_1_gram410_run8 0 0 1 10 (104364364575780) true = box17503_1_gram410_right := by decide +kernel

private def box17503_1_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram410_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a174a18731703151a870a871a484a174a1))).map Grid.toRows)
private def box17503_1_gram411_run0 : Option (Grid 11) := box17503_1_gram411_run0Rows.map Grid.ofRows
private theorem box17503_1_gram411_run0_eq : (box17503_1_gram410_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a174a18731703151a870a871a484a174a1)) = box17503_1_gram411_run0 := by decide +kernel

private def box17503_1_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram411_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a1))).map Grid.toRows)
private def box17503_1_gram411_run8 : Option (Grid 11) := box17503_1_gram411_run8Rows.map Grid.ofRows
private theorem box17503_1_gram411_run8_eq : (box17503_1_gram411_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a1)) = box17503_1_gram411_run8 := by decide +kernel

private def box17503_1_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram411_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1))).map Grid.toRows)
private def box17503_1_gram411_run16 : Option (Grid 11) := box17503_1_gram411_run16Rows.map Grid.ofRows
private theorem box17503_1_gram411_run16_eq : (box17503_1_gram411_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1)) = box17503_1_gram411_run16 := by decide +kernel

private theorem box17503_1_gram411_run : box17503_1_gram410_left.bind (run row17503Orientation.signs 23 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a174a18731703151a870a871a484a174a1) = box17503_1_gram411_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a174a18731703151a870a871a484a174a1 box17503_1_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a1 box17503_1_gram411_run8_eq (box17503_1_gram411_run16_eq))

def box17503_1_gram411 : Tree 11 := .close 23 0xa21021a99276a2857285a97475a19781827172515187a087918487a175a174a18731703151a870a871a484a174a1
private theorem box17503_1_gram411_checked : box17503_1_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram411_run (by decide +kernel)

private def box17503_1_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram410_right.bind (run row17503Orientation.signs 8 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731703150a871a470a4918484a174a1a081))).map Grid.toRows)
private def box17503_1_gram412_run0 : Option (Grid 11) := box17503_1_gram412_run0Rows.map Grid.ofRows
private theorem box17503_1_gram412_run0_eq : (box17503_1_gram410_right.bind (run row17503Orientation.signs 8 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731703150a871a470a4918484a174a1a081)) = box17503_1_gram412_run0 := by decide +kernel

private def box17503_1_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram412_run0.bind (run row17503Orientation.signs 8 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731))).map Grid.toRows)
private def box17503_1_gram412_run8 : Option (Grid 11) := box17503_1_gram412_run8Rows.map Grid.ofRows
private theorem box17503_1_gram412_run8_eq : (box17503_1_gram412_run0.bind (run row17503Orientation.signs 8 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731)) = box17503_1_gram412_run8 := by decide +kernel

private def box17503_1_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram412_run8.bind (run row17503Orientation.signs 8 0x92764081725175a197815187918475a184a0518775a14081904184a0))).map Grid.toRows)
private def box17503_1_gram412_run16 : Option (Grid 11) := box17503_1_gram412_run16Rows.map Grid.ofRows
private theorem box17503_1_gram412_run16_eq : (box17503_1_gram412_run8.bind (run row17503Orientation.signs 8 0x92764081725175a197815187918475a184a0518775a14081904184a0)) = box17503_1_gram412_run16 := by decide +kernel

private def box17503_1_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram412_run16.bind (run row17503Orientation.signs 6 0x92764081725175a197815187))).map Grid.toRows)
private def box17503_1_gram412_run24 : Option (Grid 11) := box17503_1_gram412_run24Rows.map Grid.ofRows
private theorem box17503_1_gram412_run24_eq : (box17503_1_gram412_run16.bind (run row17503Orientation.signs 6 0x92764081725175a197815187)) = box17503_1_gram412_run24 := by decide +kernel

private theorem box17503_1_gram412_run : box17503_1_gram410_right.bind (run row17503Orientation.signs 30 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731703150a871a470a4918484a174a1a081) = box17503_1_gram412_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731703150a871a470a4918484a174a1a081 box17503_1_gram412_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731 box17503_1_gram412_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x92764081725175a197815187918475a184a0518775a14081904184a0 box17503_1_gram412_run16_eq (box17503_1_gram412_run24_eq)))

private def box17503_1_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram412_run24 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram412_left : Option (Grid 11) := box17503_1_gram412_leftRows.map Grid.ofRows
private theorem box17503_1_gram412_left_eq : splitChild? row17503Orientation.signs box17503_1_gram412_run24 0 0 8 10 (-130282393000512) false = box17503_1_gram412_left := by decide +kernel

private def box17503_1_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram412_run24 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram412_right : Option (Grid 11) := box17503_1_gram412_rightRows.map Grid.ofRows
private theorem box17503_1_gram412_right_eq : splitChild? row17503Orientation.signs box17503_1_gram412_run24 0 0 8 10 (-130282393000512) true = box17503_1_gram412_right := by decide +kernel

private def box17503_1_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram412_left.bind (run row17503Orientation.signs 8 0x217661949184728184a06480218082a5408184a0))).map Grid.toRows)
private def box17503_1_gram413_run0 : Option (Grid 11) := box17503_1_gram413_run0Rows.map Grid.ofRows
private theorem box17503_1_gram413_run0_eq : (box17503_1_gram412_left.bind (run row17503Orientation.signs 8 0x217661949184728184a06480218082a5408184a0)) = box17503_1_gram413_run0 := by decide +kernel

private def box17503_1_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram413_run0.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_1_gram413_run8 : Option (Grid 11) := box17503_1_gram413_run8Rows.map Grid.ofRows
private theorem box17503_1_gram413_run8_eq : (box17503_1_gram413_run0.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_1_gram413_run8 := by decide +kernel

private theorem box17503_1_gram413_run : box17503_1_gram412_left.bind (run row17503Orientation.signs 10 0x217661949184728184a06480218082a5408184a0) = box17503_1_gram413_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x217661949184728184a06480218082a5408184a0 box17503_1_gram413_run0_eq (box17503_1_gram413_run8_eq)

def box17503_1_gram413 : Tree 11 := .close 10 0x217661949184728184a06480218082a5408184a0
private theorem box17503_1_gram413_checked : box17503_1_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram412_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram413_run (by decide +kernel)

private def box17503_1_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram412_right.bind (run row17503Orientation.signs 8 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8a08761949184908487a1a081408184a0))).map Grid.toRows)
private def box17503_1_gram414_run0 : Option (Grid 11) := box17503_1_gram414_run0Rows.map Grid.ofRows
private theorem box17503_1_gram414_run0_eq : (box17503_1_gram412_right.bind (run row17503Orientation.signs 8 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8a08761949184908487a1a081408184a0)) = box17503_1_gram414_run0 := by decide +kernel

private def box17503_1_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram414_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8))).map Grid.toRows)
private def box17503_1_gram414_run8 : Option (Grid 11) := box17503_1_gram414_run8Rows.map Grid.ofRows
private theorem box17503_1_gram414_run8_eq : (box17503_1_gram414_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8)) = box17503_1_gram414_run8 := by decide +kernel

private def box17503_1_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram414_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a182a1a981a2814081867165718271))).map Grid.toRows)
private def box17503_1_gram414_run16 : Option (Grid 11) := box17503_1_gram414_run16Rows.map Grid.ofRows
private theorem box17503_1_gram414_run16_eq : (box17503_1_gram414_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a182a1a981a2814081867165718271)) = box17503_1_gram414_run16 := by decide +kernel

private def box17503_1_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram414_run16.bind (run row17503Orientation.signs 5 0x80648692609290526052))).map Grid.toRows)
private def box17503_1_gram414_run24 : Option (Grid 11) := box17503_1_gram414_run24Rows.map Grid.ofRows
private theorem box17503_1_gram414_run24_eq : (box17503_1_gram414_run16.bind (run row17503Orientation.signs 5 0x80648692609290526052)) = box17503_1_gram414_run24 := by decide +kernel

private theorem box17503_1_gram414_run : box17503_1_gram412_right.bind (run row17503Orientation.signs 29 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8a08761949184908487a1a081408184a0) = box17503_1_gram414_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8a08761949184908487a1a081408184a0 box17503_1_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8 box17503_1_gram414_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8064869260929052605292a182a1a981a2814081867165718271 box17503_1_gram414_run16_eq (box17503_1_gram414_run24_eq)))

def box17503_1_gram414 : Tree 11 := .close 29 0x8064869260929052605292a182a1a981a2814081867165718271a25184a095802180215075a851a850a8a08761949184908487a1a081408184a0
private theorem box17503_1_gram414_checked : box17503_1_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram412_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram414_run (by decide +kernel)

def box17503_1_gram412 : Tree 11 := .split 30 0x92764081725175a197815187918475a184a0518775a14081904184a0612051a864a75187605287a140818731703150a871a470a4918484a174a1a081 8 10 (-130282393000512) box17503_1_gram413 box17503_1_gram414
private theorem box17503_1_gram412_checked : box17503_1_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram412_run box17503_1_gram412_left_eq box17503_1_gram412_right_eq box17503_1_gram413_checked box17503_1_gram414_checked

def box17503_1_gram410 : Tree 11 := .split 11 0x748184a05183a081408175a853a8a08384a1a3818031 1 10 (104364364575780) box17503_1_gram411 box17503_1_gram412
private theorem box17503_1_gram410_checked : box17503_1_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram409_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram410_run box17503_1_gram410_left_eq box17503_1_gram410_right_eq box17503_1_gram411_checked box17503_1_gram412_checked

private def box17503_1_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram409_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram415_run0 : Option (Grid 11) := box17503_1_gram415_run0Rows.map Grid.ofRows
private theorem box17503_1_gram415_run0_eq : (box17503_1_gram409_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram415_run0 := by decide +kernel

private theorem box17503_1_gram415_run : box17503_1_gram409_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram415_run0 :=
  box17503_1_gram415_run0_eq

private def box17503_1_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram415_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram415_left : Option (Grid 11) := box17503_1_gram415_leftRows.map Grid.ofRows
private theorem box17503_1_gram415_left_eq : splitChild? row17503Orientation.signs box17503_1_gram415_run0 0 0 1 10 (104364364575780) false = box17503_1_gram415_left := by decide +kernel

private def box17503_1_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram415_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram415_right : Option (Grid 11) := box17503_1_gram415_rightRows.map Grid.ofRows
private theorem box17503_1_gram415_right_eq : splitChild? row17503Orientation.signs box17503_1_gram415_run0 0 0 1 10 (104364364575780) true = box17503_1_gram415_right := by decide +kernel

private def box17503_1_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram415_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_1_gram416_run0 : Option (Grid 11) := box17503_1_gram416_run0Rows.map Grid.ofRows
private theorem box17503_1_gram416_run0_eq : (box17503_1_gram415_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_1_gram416_run0 := by decide +kernel

private theorem box17503_1_gram416_run : box17503_1_gram415_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_1_gram416_run0 :=
  box17503_1_gram416_run0_eq

private def box17503_1_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram416_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram416_left : Option (Grid 11) := box17503_1_gram416_leftRows.map Grid.ofRows
private theorem box17503_1_gram416_left_eq : splitChild? row17503Orientation.signs box17503_1_gram416_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram416_left := by decide +kernel

private def box17503_1_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram416_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram416_right : Option (Grid 11) := box17503_1_gram416_rightRows.map Grid.ofRows
private theorem box17503_1_gram416_right_eq : splitChild? row17503Orientation.signs box17503_1_gram416_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram416_right := by decide +kernel

private def box17503_1_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram416_left.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a850a882a5918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram417_run0 : Option (Grid 11) := box17503_1_gram417_run0Rows.map Grid.ofRows
private theorem box17503_1_gram417_run0_eq : (box17503_1_gram416_left.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a850a882a5918487a384a140a1a381a081)) = box17503_1_gram417_run0 := by decide +kernel

private def box17503_1_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram417_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a8))).map Grid.toRows)
private def box17503_1_gram417_run8 : Option (Grid 11) := box17503_1_gram417_run8Rows.map Grid.ofRows
private theorem box17503_1_gram417_run8_eq : (box17503_1_gram417_run0.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a8)) = box17503_1_gram417_run8 := by decide +kernel

private def box17503_1_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram417_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a1))).map Grid.toRows)
private def box17503_1_gram417_run16 : Option (Grid 11) := box17503_1_gram417_run16Rows.map Grid.ofRows
private theorem box17503_1_gram417_run16_eq : (box17503_1_gram417_run8.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a1)) = box17503_1_gram417_run16 := by decide +kernel

private def box17503_1_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram417_run16.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a980))).map Grid.toRows)
private def box17503_1_gram417_run24 : Option (Grid 11) := box17503_1_gram417_run24Rows.map Grid.ofRows
private theorem box17503_1_gram417_run24_eq : (box17503_1_gram417_run16.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a980)) = box17503_1_gram417_run24 := by decide +kernel

private def box17503_1_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram417_run24.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a0218032402130))).map Grid.toRows)
private def box17503_1_gram417_run32 : Option (Grid 11) := box17503_1_gram417_run32Rows.map Grid.ofRows
private theorem box17503_1_gram417_run32_eq : (box17503_1_gram417_run24.bind (run row17503Orientation.signs 8 0x21a77296a285924392a142a19781a251873182a0218032402130)) = box17503_1_gram417_run32 := by decide +kernel

private def box17503_1_gram417_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram417_run32.bind (run row17503Orientation.signs 5 0x21a77296a285924392a1))).map Grid.toRows)
private def box17503_1_gram417_run40 : Option (Grid 11) := box17503_1_gram417_run40Rows.map Grid.ofRows
private theorem box17503_1_gram417_run40_eq : (box17503_1_gram417_run32.bind (run row17503Orientation.signs 5 0x21a77296a285924392a1)) = box17503_1_gram417_run40 := by decide +kernel

private theorem box17503_1_gram417_run : box17503_1_gram416_left.bind (run row17503Orientation.signs 45 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a850a882a5918487a384a140a1a381a081) = box17503_1_gram417_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a850a882a5918487a384a140a1a381a081 box17503_1_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a8 box17503_1_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a1 box17503_1_gram417_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a980 box17503_1_gram417_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a285924392a142a19781a251873182a0218032402130 box17503_1_gram417_run32_eq (box17503_1_gram417_run40_eq)))))

def box17503_1_gram417 : Tree 11 := .close 45 0x21a77296a285924392a142a19781a251873182a021803240213032a8427687a1a371a25172514251a9806480215051a864a771a4605275a174a154a17481938143819041512075a851a850a882a5918487a384a140a1a381a081
private theorem box17503_1_gram417_checked : box17503_1_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram417_run (by decide +kernel)

private def box17503_1_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram416_right.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a0215053a851a850a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram418_run0 : Option (Grid 11) := box17503_1_gram418_run0Rows.map Grid.ofRows
private theorem box17503_1_gram418_run0_eq : (box17503_1_gram416_right.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a0215053a851a850a887a384a140a1a381a081)) = box17503_1_gram418_run0 := by decide +kernel

private def box17503_1_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram418_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a02150))).map Grid.toRows)
private def box17503_1_gram418_run8 : Option (Grid 11) := box17503_1_gram418_run8Rows.map Grid.ofRows
private theorem box17503_1_gram418_run8_eq : (box17503_1_gram418_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a02150)) = box17503_1_gram418_run8 := by decide +kernel

private def box17503_1_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram418_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954375a197819381))).map Grid.toRows)
private def box17503_1_gram418_run16 : Option (Grid 11) := box17503_1_gram418_run16Rows.map Grid.ofRows
private theorem box17503_1_gram418_run16_eq : (box17503_1_gram418_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592857285954375a197819381)) = box17503_1_gram418_run16 := by decide +kernel

private def box17503_1_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram418_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_1_gram418_run24 : Option (Grid 11) := box17503_1_gram418_run24Rows.map Grid.ofRows
private theorem box17503_1_gram418_run24_eq : (box17503_1_gram418_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_1_gram418_run24 := by decide +kernel

private theorem box17503_1_gram418_run : box17503_1_gram416_right.bind (run row17503Orientation.signs 25 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a0215053a851a850a887a384a140a1a381a081) = box17503_1_gram418_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a0215053a851a850a887a384a140a1a381a081 box17503_1_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a02150 box17503_1_gram418_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592857285954375a197819381 box17503_1_gram418_run16_eq (box17503_1_gram418_run24_eq)))

def box17503_1_gram418 : Tree 11 := .close 25 0x21a77296a28592857285954375a197819381438182a0918487a154a1a25184a0215053a851a850a887a384a140a1a381a081
private theorem box17503_1_gram418_checked : box17503_1_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram416_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram418_run (by decide +kernel)

def box17503_1_gram416 : Tree 11 := .split 2 0xa031a381 8 10 (-130282393000512) box17503_1_gram417 box17503_1_gram418
private theorem box17503_1_gram416_checked : box17503_1_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram416_run box17503_1_gram416_left_eq box17503_1_gram416_right_eq box17503_1_gram417_checked box17503_1_gram418_checked

private def box17503_1_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram415_right.bind (run row17503Orientation.signs 7 0xa0419041a981408191a451a484a1))).map Grid.toRows)
private def box17503_1_gram419_run0 : Option (Grid 11) := box17503_1_gram419_run0Rows.map Grid.ofRows
private theorem box17503_1_gram419_run0_eq : (box17503_1_gram415_right.bind (run row17503Orientation.signs 7 0xa0419041a981408191a451a484a1)) = box17503_1_gram419_run0 := by decide +kernel

private theorem box17503_1_gram419_run : box17503_1_gram415_right.bind (run row17503Orientation.signs 7 0xa0419041a981408191a451a484a1) = box17503_1_gram419_run0 :=
  box17503_1_gram419_run0_eq

private def box17503_1_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram419_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram419_left : Option (Grid 11) := box17503_1_gram419_leftRows.map Grid.ofRows
private theorem box17503_1_gram419_left_eq : splitChild? row17503Orientation.signs box17503_1_gram419_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram419_left := by decide +kernel

private def box17503_1_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram419_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram419_right : Option (Grid 11) := box17503_1_gram419_rightRows.map Grid.ofRows
private theorem box17503_1_gram419_right_eq : splitChild? row17503Orientation.signs box17503_1_gram419_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram419_right := by decide +kernel

private def box17503_1_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram419_left.bind (run row17503Orientation.signs 8 0x71a474a1745375a154a1438175a853a891a851a882a5a28584a1a381))).map Grid.toRows)
private def box17503_1_gram420_run0 : Option (Grid 11) := box17503_1_gram420_run0Rows.map Grid.ofRows
private theorem box17503_1_gram420_run0_eq : (box17503_1_gram419_left.bind (run row17503Orientation.signs 8 0x71a474a1745375a154a1438175a853a891a851a882a5a28584a1a381)) = box17503_1_gram420_run0 := by decide +kernel

private def box17503_1_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram420_run0.bind (run row17503Orientation.signs 6 0x71a474a1745375a154a14381))).map Grid.toRows)
private def box17503_1_gram420_run8 : Option (Grid 11) := box17503_1_gram420_run8Rows.map Grid.ofRows
private theorem box17503_1_gram420_run8_eq : (box17503_1_gram420_run0.bind (run row17503Orientation.signs 6 0x71a474a1745375a154a14381)) = box17503_1_gram420_run8 := by decide +kernel

private theorem box17503_1_gram420_run : box17503_1_gram419_left.bind (run row17503Orientation.signs 14 0x71a474a1745375a154a1438175a853a891a851a882a5a28584a1a381) = box17503_1_gram420_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x71a474a1745375a154a1438175a853a891a851a882a5a28584a1a381 box17503_1_gram420_run0_eq (box17503_1_gram420_run8_eq)

private def box17503_1_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram420_run8 0 0 1 8 (132432779278012) false).map Grid.toRows)
private def box17503_1_gram420_left : Option (Grid 11) := box17503_1_gram420_leftRows.map Grid.ofRows
private theorem box17503_1_gram420_left_eq : splitChild? row17503Orientation.signs box17503_1_gram420_run8 0 0 1 8 (132432779278012) false = box17503_1_gram420_left := by decide +kernel

private def box17503_1_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram420_run8 0 0 1 8 (132432779278012) true).map Grid.toRows)
private def box17503_1_gram420_right : Option (Grid 11) := box17503_1_gram420_rightRows.map Grid.ofRows
private theorem box17503_1_gram420_right_eq : splitChild? row17503Orientation.signs box17503_1_gram420_run8 0 0 1 8 (132432779278012) true = box17503_1_gram420_right := by decide +kernel

private def box17503_1_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram420_left.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a8918487a184a190a170a1a0818031))).map Grid.toRows)
private def box17503_1_gram421_run0 : Option (Grid 11) := box17503_1_gram421_run0Rows.map Grid.ofRows
private theorem box17503_1_gram421_run0_eq : (box17503_1_gram420_left.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a8918487a184a190a170a1a0818031)) = box17503_1_gram421_run0 := by decide +kernel

private def box17503_1_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram421_run0.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a8))).map Grid.toRows)
private def box17503_1_gram421_run8 : Option (Grid 11) := box17503_1_gram421_run8Rows.map Grid.ofRows
private theorem box17503_1_gram421_run8_eq : (box17503_1_gram421_run0.bind (run row17503Orientation.signs 8 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a8)) = box17503_1_gram421_run8 := by decide +kernel

private def box17503_1_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram421_run8.bind (run row17503Orientation.signs 8 0x9076608486929762605292a1978172819081))).map Grid.toRows)
private def box17503_1_gram421_run16 : Option (Grid 11) := box17503_1_gram421_run16Rows.map Grid.ofRows
private theorem box17503_1_gram421_run16_eq : (box17503_1_gram421_run8.bind (run row17503Orientation.signs 8 0x9076608486929762605292a1978172819081)) = box17503_1_gram421_run16 := by decide +kernel

private def box17503_1_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram421_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_1_gram421_run24 : Option (Grid 11) := box17503_1_gram421_run24Rows.map Grid.ofRows
private theorem box17503_1_gram421_run24_eq : (box17503_1_gram421_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_1_gram421_run24 := by decide +kernel

private theorem box17503_1_gram421_run : box17503_1_gram420_left.bind (run row17503Orientation.signs 25 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a8918487a184a190a170a1a0818031) = box17503_1_gram421_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a8918487a184a190a170a1a0818031 box17503_1_gram421_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a8 box17503_1_gram421_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9076608486929762605292a1978172819081 box17503_1_gram421_run16_eq (box17503_1_gram421_run24_eq)))

def box17503_1_gram421 : Tree 11 := .close 25 0x9076608486929762605292a19781728190814081a2518731703182a0a980218051a850a8918487a184a190a170a1a0818031
private theorem box17503_1_gram421_checked : box17503_1_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram420_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram421_run (by decide +kernel)

private def box17503_1_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram420_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a85198918490847183954387a184a190a193814381a0818031))).map Grid.toRows)
private def box17503_1_gram422_run0 : Option (Grid 11) := box17503_1_gram422_run0Rows.map Grid.ofRows
private theorem box17503_1_gram422_run0_eq : (box17503_1_gram420_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a85198918490847183954387a184a190a193814381a0818031)) = box17503_1_gram422_run0 := by decide +kernel

private def box17503_1_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram422_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a85198918490847183))).map Grid.toRows)
private def box17503_1_gram422_run8 : Option (Grid 11) := box17503_1_gram422_run8Rows.map Grid.ofRows
private theorem box17503_1_gram422_run8_eq : (box17503_1_gram422_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a9802180215051a850a85198918490847183)) = box17503_1_gram422_run8 := by decide +kernel

private def box17503_1_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram422_run8.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a980))).map Grid.toRows)
private def box17503_1_gram422_run16 : Option (Grid 11) := box17503_1_gram422_run16Rows.map Grid.ofRows
private theorem box17503_1_gram422_run16_eq : (box17503_1_gram422_run8.bind (run row17503Orientation.signs 6 0x927697a192a172a1a251a980)) = box17503_1_gram422_run16 := by decide +kernel

private theorem box17503_1_gram422_run : box17503_1_gram420_right.bind (run row17503Orientation.signs 22 0x927697a192a172a1a251a9802180215051a850a85198918490847183954387a184a190a193814381a0818031) = box17503_1_gram422_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927697a192a172a1a251a9802180215051a850a85198918490847183954387a184a190a193814381a0818031 box17503_1_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a251a9802180215051a850a85198918490847183 box17503_1_gram422_run8_eq (box17503_1_gram422_run16_eq))

def box17503_1_gram422 : Tree 11 := .close 22 0x927697a192a172a1a251a9802180215051a850a85198918490847183954387a184a190a193814381a0818031
private theorem box17503_1_gram422_checked : box17503_1_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram420_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram422_run (by decide +kernel)

def box17503_1_gram420 : Tree 11 := .split 14 0x71a474a1745375a154a1438175a853a891a851a882a5a28584a1a381 1 8 (132432779278012) box17503_1_gram421 box17503_1_gram422
private theorem box17503_1_gram420_checked : box17503_1_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram419_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram420_run box17503_1_gram420_left_eq box17503_1_gram420_right_eq box17503_1_gram421_checked box17503_1_gram422_checked

private def box17503_1_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram419_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381a251215075a853a851a850a8a381a081))).map Grid.toRows)
private def box17503_1_gram423_run0 : Option (Grid 11) := box17503_1_gram423_run0Rows.map Grid.ofRows
private theorem box17503_1_gram423_run0_eq : (box17503_1_gram419_right.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381a251215075a853a851a850a8a381a081)) = box17503_1_gram423_run0 := by decide +kernel

private def box17503_1_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram423_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381))).map Grid.toRows)
private def box17503_1_gram423_run8 : Option (Grid 11) := box17503_1_gram423_run8Rows.map Grid.ofRows
private theorem box17503_1_gram423_run8_eq : (box17503_1_gram423_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381)) = box17503_1_gram423_run8 := by decide +kernel

private def box17503_1_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram423_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a475a1))).map Grid.toRows)
private def box17503_1_gram423_run16 : Option (Grid 11) := box17503_1_gram423_run16Rows.map Grid.ofRows
private theorem box17503_1_gram423_run16_eq : (box17503_1_gram423_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927672a5a28597a475a1)) = box17503_1_gram423_run16 := by decide +kernel

private theorem box17503_1_gram423_run : box17503_1_gram419_right.bind (run row17503Orientation.signs 24 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381a251215075a853a851a850a8a381a081) = box17503_1_gram423_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381a251215075a853a851a850a8a381a081 box17503_1_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381 box17503_1_gram423_run8_eq (box17503_1_gram423_run16_eq))

def box17503_1_gram423 : Tree 11 := .close 24 0x312021a932a8927672a5a28597a475a174a1a37182a071a4745375a154a14381a251215075a853a851a850a8a381a081
private theorem box17503_1_gram423_checked : box17503_1_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram419_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram423_run (by decide +kernel)

def box17503_1_gram419 : Tree 11 := .split 7 0xa0419041a981408191a451a484a1 8 10 (-130282393000512) box17503_1_gram420 box17503_1_gram423
private theorem box17503_1_gram419_checked : box17503_1_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram415_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram419_run box17503_1_gram419_left_eq box17503_1_gram419_right_eq box17503_1_gram420_checked box17503_1_gram423_checked

def box17503_1_gram415 : Tree 11 := .split 1 0x8031 1 10 (104364364575780) box17503_1_gram416 box17503_1_gram419
private theorem box17503_1_gram415_checked : box17503_1_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram409_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram415_run box17503_1_gram415_left_eq box17503_1_gram415_right_eq box17503_1_gram416_checked box17503_1_gram419_checked

def box17503_1_gram409 : Tree 11 := .split 1 0x82a5 1 8 (119903842321146) box17503_1_gram410 box17503_1_gram415
private theorem box17503_1_gram409_checked : box17503_1_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram409_run box17503_1_gram409_left_eq box17503_1_gram409_right_eq box17503_1_gram410_checked box17503_1_gram415_checked

private theorem box17503_1_gram424_run : box17503_1_gram408_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram408_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram408_right

private def box17503_1_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram408_right 0 0 1 8 (119903842321146) false).map Grid.toRows)
private def box17503_1_gram424_left : Option (Grid 11) := box17503_1_gram424_leftRows.map Grid.ofRows
private theorem box17503_1_gram424_left_eq : splitChild? row17503Orientation.signs box17503_1_gram408_right 0 0 1 8 (119903842321146) false = box17503_1_gram424_left := by decide +kernel

private def box17503_1_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram408_right 0 0 1 8 (119903842321146) true).map Grid.toRows)
private def box17503_1_gram424_right : Option (Grid 11) := box17503_1_gram424_rightRows.map Grid.ofRows
private theorem box17503_1_gram424_right_eq : splitChild? row17503Orientation.signs box17503_1_gram408_right 0 0 1 8 (119903842321146) true = box17503_1_gram424_right := by decide +kernel

private def box17503_1_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram424_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a0814081918487a3a08384a1a38187318031))).map Grid.toRows)
private def box17503_1_gram425_run0 : Option (Grid 11) := box17503_1_gram425_run0Rows.map Grid.ofRows
private theorem box17503_1_gram425_run0_eq : (box17503_1_gram424_left.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a0814081918487a3a08384a1a38187318031)) = box17503_1_gram425_run0 := by decide +kernel

private def box17503_1_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram425_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a081))).map Grid.toRows)
private def box17503_1_gram425_run8 : Option (Grid 11) := box17503_1_gram425_run8Rows.map Grid.ofRows
private theorem box17503_1_gram425_run8_eq : (box17503_1_gram425_run0.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a081)) = box17503_1_gram425_run8 := by decide +kernel

private def box17503_1_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram425_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a25172518731))).map Grid.toRows)
private def box17503_1_gram425_run16 : Option (Grid 11) := box17503_1_gram425_run16Rows.map Grid.ofRows
private theorem box17503_1_gram425_run16_eq : (box17503_1_gram425_run8.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a25172518731)) = box17503_1_gram425_run16 := by decide +kernel

private def box17503_1_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram425_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a974))).map Grid.toRows)
private def box17503_1_gram425_run24 : Option (Grid 11) := box17503_1_gram425_run24Rows.map Grid.ofRows
private theorem box17503_1_gram425_run24_eq : (box17503_1_gram425_run16.bind (run row17503Orientation.signs 8 0x521021a950a85187a0879276a28572859184a974)) = box17503_1_gram425_run24 := by decide +kernel

private def box17503_1_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram425_run24.bind (run row17503Orientation.signs 2 0x521021a9))).map Grid.toRows)
private def box17503_1_gram425_run32 : Option (Grid 11) := box17503_1_gram425_run32Rows.map Grid.ofRows
private theorem box17503_1_gram425_run32_eq : (box17503_1_gram425_run24.bind (run row17503Orientation.signs 2 0x521021a9)) = box17503_1_gram425_run32 := by decide +kernel

private theorem box17503_1_gram425_run : box17503_1_gram424_left.bind (run row17503Orientation.signs 34 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a0814081918487a3a08384a1a38187318031) = box17503_1_gram425_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a0814081918487a3a08384a1a38187318031 box17503_1_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a081 box17503_1_gram425_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a25172518731 box17503_1_gram425_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x521021a950a85187a0879276a28572859184a974 box17503_1_gram425_run24_eq (box17503_1_gram425_run32_eq))))

def box17503_1_gram425 : Tree 11 := .close 34 0x521021a950a85187a0879276a28572859184a97450a274a1978174818271a2517251873184a075a851a85187a087718387a1a0814081918487a3a08384a1a38187318031
private theorem box17503_1_gram425_checked : box17503_1_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram424_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram425_run (by decide +kernel)

private def box17503_1_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram424_right.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_1_gram426_run0 : Option (Grid 11) := box17503_1_gram426_run0Rows.map Grid.ofRows
private theorem box17503_1_gram426_run0_eq : (box17503_1_gram424_right.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_1_gram426_run0 := by decide +kernel

private theorem box17503_1_gram426_run : box17503_1_gram424_right.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_1_gram426_run0 :=
  box17503_1_gram426_run0_eq

private def box17503_1_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram426_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram426_left : Option (Grid 11) := box17503_1_gram426_leftRows.map Grid.ofRows
private theorem box17503_1_gram426_left_eq : splitChild? row17503Orientation.signs box17503_1_gram426_run0 0 0 1 10 (104364364575780) false = box17503_1_gram426_left := by decide +kernel

private def box17503_1_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram426_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram426_right : Option (Grid 11) := box17503_1_gram426_rightRows.map Grid.ofRows
private theorem box17503_1_gram426_right_eq : splitChild? row17503Orientation.signs box17503_1_gram426_run0 0 0 1 10 (104364364575780) true = box17503_1_gram426_right := by decide +kernel

private def box17503_1_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram426_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a174814081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram427_run0 : Option (Grid 11) := box17503_1_gram427_run0Rows.map Grid.ofRows
private theorem box17503_1_gram427_run0_eq : (box17503_1_gram426_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a174814081a25151a887a384a1a381a081)) = box17503_1_gram427_run0 := by decide +kernel

private def box17503_1_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram427_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a1))).map Grid.toRows)
private def box17503_1_gram427_run8 : Option (Grid 11) := box17503_1_gram427_run8Rows.map Grid.ofRows
private theorem box17503_1_gram427_run8_eq : (box17503_1_gram427_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a1)) = box17503_1_gram427_run8 := by decide +kernel

private def box17503_1_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram427_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a197818731))).map Grid.toRows)
private def box17503_1_gram427_run16 : Option (Grid 11) := box17503_1_gram427_run16Rows.map Grid.ofRows
private theorem box17503_1_gram427_run16_eq : (box17503_1_gram427_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a174a197818731)) = box17503_1_gram427_run16 := by decide +kernel

private def box17503_1_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram427_run16.bind (run row17503Orientation.signs 2 0x21a99276))).map Grid.toRows)
private def box17503_1_gram427_run24 : Option (Grid 11) := box17503_1_gram427_run24Rows.map Grid.ofRows
private theorem box17503_1_gram427_run24_eq : (box17503_1_gram427_run16.bind (run row17503Orientation.signs 2 0x21a99276)) = box17503_1_gram427_run24 := by decide +kernel

private theorem box17503_1_gram427_run : box17503_1_gram426_left.bind (run row17503Orientation.signs 26 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a174814081a25151a887a384a1a381a081) = box17503_1_gram427_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a174814081a25151a887a384a1a381a081 box17503_1_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a1 box17503_1_gram427_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a99276a28572859184a97475a174a197818731 box17503_1_gram427_run16_eq (box17503_1_gram427_run24_eq)))

def box17503_1_gram427 : Tree 11 := .close 26 0x21a99276a28572859184a97475a174a19781873184a082a05187a08771a4918487a174a174814081a25151a887a384a1a381a081
private theorem box17503_1_gram427_checked : box17503_1_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram427_run (by decide +kernel)

private def box17503_1_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram426_right.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a870a851a4918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_1_gram428_run0 : Option (Grid 11) := box17503_1_gram428_run0Rows.map Grid.ofRows
private theorem box17503_1_gram428_run0_eq : (box17503_1_gram426_right.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a870a851a4918487a384a1a381a081a371)) = box17503_1_gram428_run0 := by decide +kernel

private def box17503_1_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram428_run0.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a8))).map Grid.toRows)
private def box17503_1_gram428_run8 : Option (Grid 11) := box17503_1_gram428_run8Rows.map Grid.ofRows
private theorem box17503_1_gram428_run8_eq : (box17503_1_gram428_run0.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a8)) = box17503_1_gram428_run8 := by decide +kernel

private def box17503_1_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram428_run8.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a19781))).map Grid.toRows)
private def box17503_1_gram428_run16 : Option (Grid 11) := box17503_1_gram428_run16Rows.map Grid.ofRows
private theorem box17503_1_gram428_run16_eq : (box17503_1_gram428_run8.bind (run row17503Orientation.signs 8 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a19781)) = box17503_1_gram428_run16 := by decide +kernel

private def box17503_1_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram428_run16.bind (run row17503Orientation.signs 6 0x92a1a92121a021a99276a285))).map Grid.toRows)
private def box17503_1_gram428_run24 : Option (Grid 11) := box17503_1_gram428_run24Rows.map Grid.ofRows
private theorem box17503_1_gram428_run24_eq : (box17503_1_gram428_run16.bind (run row17503Orientation.signs 6 0x92a1a92121a021a99276a285)) = box17503_1_gram428_run24 := by decide +kernel

private theorem box17503_1_gram428_run : box17503_1_gram426_right.bind (run row17503Orientation.signs 30 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a870a851a4918487a384a1a381a081a371) = box17503_1_gram428_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a870a851a4918487a384a1a381a081a371 box17503_1_gram428_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a8 box17503_1_gram428_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a19781 box17503_1_gram428_run16_eq (box17503_1_gram428_run24_eq)))

def box17503_1_gram428 : Tree 11 := .close 30 0x92a1a92121a021a99276a285728582a0a2858270a97475a174a197817251703171a4748187a175a175a851a870a851a4918487a384a1a381a081a371
private theorem box17503_1_gram428_checked : box17503_1_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram426_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram428_run (by decide +kernel)

def box17503_1_gram426 : Tree 11 := .split 3 0xa083a3818031 1 10 (104364364575780) box17503_1_gram427 box17503_1_gram428
private theorem box17503_1_gram426_checked : box17503_1_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram424_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram426_run box17503_1_gram426_left_eq box17503_1_gram426_right_eq box17503_1_gram427_checked box17503_1_gram428_checked

def box17503_1_gram424 : Tree 11 := .split 0 0x0 1 8 (119903842321146) box17503_1_gram425 box17503_1_gram426
private theorem box17503_1_gram424_checked : box17503_1_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram424_run box17503_1_gram424_left_eq box17503_1_gram424_right_eq box17503_1_gram425_checked box17503_1_gram426_checked

def box17503_1_gram408 : Tree 11 := .split 1 0xa371 8 10 (-117323378788146) box17503_1_gram409 box17503_1_gram424
theorem box17503_1_gram408_checked : box17503_1_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram407_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram408_run box17503_1_gram408_left_eq box17503_1_gram408_right_eq box17503_1_gram409_checked box17503_1_gram424_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
