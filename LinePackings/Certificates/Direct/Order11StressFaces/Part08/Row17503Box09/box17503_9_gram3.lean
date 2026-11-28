module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_9_gram3_run0 : Option (Grid 11) := box17503_9_gram3_run0Rows.map Grid.ofRows
private theorem box17503_9_gram3_run0_eq : (box17503_9_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_9_gram3_run0 := by decide +kernel

private theorem box17503_9_gram3_run : box17503_9_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_9_gram3_run0 :=
  box17503_9_gram3_run0_eq

private def box17503_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram3_run0 0 0 1 10 (47626367285479) false).map Grid.toRows)
private def box17503_9_gram3_left : Option (Grid 11) := box17503_9_gram3_leftRows.map Grid.ofRows
private theorem box17503_9_gram3_left_eq : splitChild? row17503Orientation.signs box17503_9_gram3_run0 0 0 1 10 (47626367285479) false = box17503_9_gram3_left := by decide +kernel

private def box17503_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram3_run0 0 0 1 10 (47626367285479) true).map Grid.toRows)
private def box17503_9_gram3_right : Option (Grid 11) := box17503_9_gram3_rightRows.map Grid.ofRows
private theorem box17503_9_gram3_right_eq : splitChild? row17503Orientation.signs box17503_9_gram3_run0 0 0 1 10 (47626367285479) true = box17503_9_gram3_right := by decide +kernel

private def box17503_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram3_left.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_9_gram4_run0 : Option (Grid 11) := box17503_9_gram4_run0Rows.map Grid.ofRows
private theorem box17503_9_gram4_run0_eq : (box17503_9_gram3_left.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_9_gram4_run0 := by decide +kernel

private theorem box17503_9_gram4_run : box17503_9_gram3_left.bind (run row17503Orientation.signs 1 0x42a1) = box17503_9_gram4_run0 :=
  box17503_9_gram4_run0_eq

private def box17503_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram4_run0 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram4_left : Option (Grid 11) := box17503_9_gram4_leftRows.map Grid.ofRows
private theorem box17503_9_gram4_left_eq : splitChild? row17503Orientation.signs box17503_9_gram4_run0 0 0 1 8 (52178918559892) false = box17503_9_gram4_left := by decide +kernel

private def box17503_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram4_run0 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram4_right : Option (Grid 11) := box17503_9_gram4_rightRows.map Grid.ofRows
private theorem box17503_9_gram4_right_eq : splitChild? row17503Orientation.signs box17503_9_gram4_run0 0 0 1 8 (52178918559892) true = box17503_9_gram4_right := by decide +kernel

private def box17503_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_9_gram5_run0 : Option (Grid 11) := box17503_9_gram5_run0Rows.map Grid.ofRows
private theorem box17503_9_gram5_run0_eq : (box17503_9_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_9_gram5_run0 := by decide +kernel

private theorem box17503_9_gram5_run : box17503_9_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_9_gram5_run0 :=
  box17503_9_gram5_run0_eq

def box17503_9_gram5 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_9_gram5_checked : box17503_9_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram5_run (by decide +kernel)

private def box17503_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram4_right.bind (run row17503Orientation.signs 4 0x4210408184a18031))).map Grid.toRows)
private def box17503_9_gram6_run0 : Option (Grid 11) := box17503_9_gram6_run0Rows.map Grid.ofRows
private theorem box17503_9_gram6_run0_eq : (box17503_9_gram4_right.bind (run row17503Orientation.signs 4 0x4210408184a18031)) = box17503_9_gram6_run0 := by decide +kernel

private theorem box17503_9_gram6_run : box17503_9_gram4_right.bind (run row17503Orientation.signs 4 0x4210408184a18031) = box17503_9_gram6_run0 :=
  box17503_9_gram6_run0_eq

private def box17503_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram6_run0 0 0 8 10 (-153206255744116) false).map Grid.toRows)
private def box17503_9_gram6_left : Option (Grid 11) := box17503_9_gram6_leftRows.map Grid.ofRows
private theorem box17503_9_gram6_left_eq : splitChild? row17503Orientation.signs box17503_9_gram6_run0 0 0 8 10 (-153206255744116) false = box17503_9_gram6_left := by decide +kernel

private def box17503_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram6_run0 0 0 8 10 (-153206255744116) true).map Grid.toRows)
private def box17503_9_gram6_right : Option (Grid 11) := box17503_9_gram6_rightRows.map Grid.ofRows
private theorem box17503_9_gram6_right_eq : splitChild? row17503Orientation.signs box17503_9_gram6_run0 0 0 8 10 (-153206255744116) true = box17503_9_gram6_right := by decide +kernel

private def box17503_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram6_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180824082a5a2854081824082a584a1a981))).map Grid.toRows)
private def box17503_9_gram7_run0 : Option (Grid 11) := box17503_9_gram7_run0Rows.map Grid.ofRows
private theorem box17503_9_gram7_run0_eq : (box17503_9_gram6_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180824082a5a2854081824082a584a1a981)) = box17503_9_gram7_run0 := by decide +kernel

private def box17503_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram7_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180))).map Grid.toRows)
private def box17503_9_gram7_run8 : Option (Grid 11) := box17503_9_gram7_run8Rows.map Grid.ofRows
private theorem box17503_9_gram7_run8_eq : (box17503_9_gram7_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180)) = box17503_9_gram7_run8 := by decide +kernel

private def box17503_9_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram7_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a2))).map Grid.toRows)
private def box17503_9_gram7_run16 : Option (Grid 11) := box17503_9_gram7_run16Rows.map Grid.ofRows
private theorem box17503_9_gram7_run16_eq : (box17503_9_gram7_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a2)) = box17503_9_gram7_run16 := by decide +kernel

private def box17503_9_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram7_run16.bind (run row17503Orientation.signs 7 0xa94292a142a1a981a281a921a821))).map Grid.toRows)
private def box17503_9_gram7_run24 : Option (Grid 11) := box17503_9_gram7_run24Rows.map Grid.ofRows
private theorem box17503_9_gram7_run24_eq : (box17503_9_gram7_run16.bind (run row17503Orientation.signs 7 0xa94292a142a1a981a281a921a821)) = box17503_9_gram7_run24 := by decide +kernel

private theorem box17503_9_gram7_run : box17503_9_gram6_left.bind (run row17503Orientation.signs 31 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180824082a5a2854081824082a584a1a981) = box17503_9_gram7_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180824082a5a2854081824082a584a1a981 box17503_9_gram7_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180 box17503_9_gram7_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a2 box17503_9_gram7_run16_eq (box17503_9_gram7_run24_eq)))

def box17503_9_gram7 : Tree 11 := .close 31 0xa94292a142a1a981a281a921a8214280218042102198927682a5a28591a281a2a182976292a182a172a1a2812180824082a5a2854081824082a584a1a981
private theorem box17503_9_gram7_checked : box17503_9_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram7_run (by decide +kernel)

private def box17503_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram6_right.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_9_gram8_run0 : Option (Grid 11) := box17503_9_gram8_run0Rows.map Grid.ofRows
private theorem box17503_9_gram8_run0_eq : (box17503_9_gram6_right.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_9_gram8_run0 := by decide +kernel

private theorem box17503_9_gram8_run : box17503_9_gram6_right.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_9_gram8_run0 :=
  box17503_9_gram8_run0_eq

def box17503_9_gram8 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_9_gram8_checked : box17503_9_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram8_run (by decide +kernel)

def box17503_9_gram6 : Tree 11 := .split 4 0x4210408184a18031 8 10 (-153206255744116) box17503_9_gram7 box17503_9_gram8
private theorem box17503_9_gram6_checked : box17503_9_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram6_run box17503_9_gram6_left_eq box17503_9_gram6_right_eq box17503_9_gram7_checked box17503_9_gram8_checked

def box17503_9_gram4 : Tree 11 := .split 1 0x42a1 1 8 (52178918559892) box17503_9_gram5 box17503_9_gram6
private theorem box17503_9_gram4_checked : box17503_9_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram4_run box17503_9_gram4_left_eq box17503_9_gram4_right_eq box17503_9_gram5_checked box17503_9_gram6_checked

private theorem box17503_9_gram9_run : box17503_9_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram3_right

private def box17503_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram3_right 0 0 8 10 (-148219712155364) false).map Grid.toRows)
private def box17503_9_gram9_left : Option (Grid 11) := box17503_9_gram9_leftRows.map Grid.ofRows
private theorem box17503_9_gram9_left_eq : splitChild? row17503Orientation.signs box17503_9_gram3_right 0 0 8 10 (-148219712155364) false = box17503_9_gram9_left := by decide +kernel

private def box17503_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram3_right 0 0 8 10 (-148219712155364) true).map Grid.toRows)
private def box17503_9_gram9_right : Option (Grid 11) := box17503_9_gram9_rightRows.map Grid.ofRows
private theorem box17503_9_gram9_right_eq : splitChild? row17503Orientation.signs box17503_9_gram3_right 0 0 8 10 (-148219712155364) true = box17503_9_gram9_right := by decide +kernel

private def box17503_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_9_gram10_run0 : Option (Grid 11) := box17503_9_gram10_run0Rows.map Grid.ofRows
private theorem box17503_9_gram10_run0_eq : (box17503_9_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5)) = box17503_9_gram10_run0 := by decide +kernel

private theorem box17503_9_gram10_run : box17503_9_gram9_left.bind (run row17503Orientation.signs 7 0x82a5a28582a5a28582a5a28582a5) = box17503_9_gram10_run0 :=
  box17503_9_gram10_run0_eq

private def box17503_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram10_run0 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram10_left : Option (Grid 11) := box17503_9_gram10_leftRows.map Grid.ofRows
private theorem box17503_9_gram10_left_eq : splitChild? row17503Orientation.signs box17503_9_gram10_run0 0 0 1 8 (52178918559892) false = box17503_9_gram10_left := by decide +kernel

private def box17503_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram10_run0 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram10_right : Option (Grid 11) := box17503_9_gram10_rightRows.map Grid.ofRows
private theorem box17503_9_gram10_right_eq : splitChild? row17503Orientation.signs box17503_9_gram10_run0 0 0 1 8 (52178918559892) true = box17503_9_gram10_right := by decide +kernel

private def box17503_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram10_left.bind (run row17503Orientation.signs 8 0xa081a0414210408186716120618384a187312180))).map Grid.toRows)
private def box17503_9_gram11_run0 : Option (Grid 11) := box17503_9_gram11_run0Rows.map Grid.ofRows
private theorem box17503_9_gram11_run0_eq : (box17503_9_gram10_left.bind (run row17503Orientation.signs 8 0xa081a0414210408186716120618384a187312180)) = box17503_9_gram11_run0 := by decide +kernel

private def box17503_9_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram11_run0.bind (run row17503Orientation.signs 2 0xa081a041))).map Grid.toRows)
private def box17503_9_gram11_run8 : Option (Grid 11) := box17503_9_gram11_run8Rows.map Grid.ofRows
private theorem box17503_9_gram11_run8_eq : (box17503_9_gram11_run0.bind (run row17503Orientation.signs 2 0xa081a041)) = box17503_9_gram11_run8 := by decide +kernel

private theorem box17503_9_gram11_run : box17503_9_gram10_left.bind (run row17503Orientation.signs 10 0xa081a0414210408186716120618384a187312180) = box17503_9_gram11_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa081a0414210408186716120618384a187312180 box17503_9_gram11_run0_eq (box17503_9_gram11_run8_eq)

private def box17503_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram11_run8 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram11_left : Option (Grid 11) := box17503_9_gram11_leftRows.map Grid.ofRows
private theorem box17503_9_gram11_left_eq : splitChild? row17503Orientation.signs box17503_9_gram11_run8 0 0 1 10 (72774703502950) false = box17503_9_gram11_left := by decide +kernel

private def box17503_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram11_run8 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram11_right : Option (Grid 11) := box17503_9_gram11_rightRows.map Grid.ofRows
private theorem box17503_9_gram11_right_eq : splitChild? row17503Orientation.signs box17503_9_gram11_run8 0 0 1 10 (72774703502950) true = box17503_9_gram11_right := by decide +kernel

private def box17503_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram11_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_9_gram12_run0 : Option (Grid 11) := box17503_9_gram12_run0Rows.map Grid.ofRows
private theorem box17503_9_gram12_run0_eq : (box17503_9_gram11_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_9_gram12_run0 := by decide +kernel

private theorem box17503_9_gram12_run : box17503_9_gram11_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_9_gram12_run0 :=
  box17503_9_gram12_run0_eq

def box17503_9_gram12 : Tree 11 := .close 1 0x87a1
private theorem box17503_9_gram12_checked : box17503_9_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram12_run (by decide +kernel)

private def box17503_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram11_right.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084a98197814281408142a0918484a1a041))).map Grid.toRows)
private def box17503_9_gram13_run0 : Option (Grid 11) := box17503_9_gram13_run0Rows.map Grid.ofRows
private theorem box17503_9_gram13_run0_eq : (box17503_9_gram11_right.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084a98197814281408142a0918484a1a041)) = box17503_9_gram13_run0 := by decide +kernel

private def box17503_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram13_run0.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084))).map Grid.toRows)
private def box17503_9_gram13_run8 : Option (Grid 11) := box17503_9_gram13_run8Rows.map Grid.ofRows
private theorem box17503_9_gram13_run8_eq : (box17503_9_gram13_run0.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084)) = box17503_9_gram13_run8 := by decide +kernel

private def box17503_9_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram13_run8.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a84296))).map Grid.toRows)
private def box17503_9_gram13_run16 : Option (Grid 11) := box17503_9_gram13_run16Rows.map Grid.ofRows
private theorem box17503_9_gram13_run16_eq : (box17503_9_gram13_run8.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a84296)) = box17503_9_gram13_run16 := by decide +kernel

private def box17503_9_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram13_run16.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a1))).map Grid.toRows)
private def box17503_9_gram13_run24 : Option (Grid 11) := box17503_9_gram13_run24Rows.map Grid.ofRows
private theorem box17503_9_gram13_run24_eq : (box17503_9_gram13_run16.bind (run row17503Orientation.signs 8 0x842121804296927682a5a28581a292a1)) = box17503_9_gram13_run24 := by decide +kernel

private theorem box17503_9_gram13_run : box17503_9_gram11_right.bind (run row17503Orientation.signs 32 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084a98197814281408142a0918484a1a041) = box17503_9_gram13_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084a98197814281408142a0918484a1a041 box17503_9_gram13_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084 box17503_9_gram13_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a84296 box17503_9_gram13_run16_eq (box17503_9_gram13_run24_eq)))

def box17503_9_gram13 : Tree 11 := .close 32 0x842121804296927682a5a28581a292a182a172a1a981a8212180642021a8429682a5a28592a482a14280a24064206084a98197814281408142a0918484a1a041
private theorem box17503_9_gram13_checked : box17503_9_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram13_run (by decide +kernel)

def box17503_9_gram11 : Tree 11 := .split 10 0xa081a0414210408186716120618384a187312180 1 10 (72774703502950) box17503_9_gram12 box17503_9_gram13
private theorem box17503_9_gram11_checked : box17503_9_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram11_run box17503_9_gram11_left_eq box17503_9_gram11_right_eq box17503_9_gram12_checked box17503_9_gram13_checked

private def box17503_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram10_right.bind (run row17503Orientation.signs 7 0x408184a0a0414081218084a18031))).map Grid.toRows)
private def box17503_9_gram14_run0 : Option (Grid 11) := box17503_9_gram14_run0Rows.map Grid.ofRows
private theorem box17503_9_gram14_run0_eq : (box17503_9_gram10_right.bind (run row17503Orientation.signs 7 0x408184a0a0414081218084a18031)) = box17503_9_gram14_run0 := by decide +kernel

private theorem box17503_9_gram14_run : box17503_9_gram10_right.bind (run row17503Orientation.signs 7 0x408184a0a0414081218084a18031) = box17503_9_gram14_run0 :=
  box17503_9_gram14_run0_eq

private def box17503_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram14_run0 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram14_left : Option (Grid 11) := box17503_9_gram14_leftRows.map Grid.ofRows
private theorem box17503_9_gram14_left_eq : splitChild? row17503Orientation.signs box17503_9_gram14_run0 0 0 1 10 (72774703502950) false = box17503_9_gram14_left := by decide +kernel

private def box17503_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram14_run0 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram14_right : Option (Grid 11) := box17503_9_gram14_rightRows.map Grid.ofRows
private theorem box17503_9_gram14_right_eq : splitChild? row17503Orientation.signs box17503_9_gram14_run0 0 0 1 10 (72774703502950) true = box17503_9_gram14_right := by decide +kernel

private def box17503_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram14_left.bind (run row17503Orientation.signs 6 0xa241428042814081421084a1))).map Grid.toRows)
private def box17503_9_gram15_run0 : Option (Grid 11) := box17503_9_gram15_run0Rows.map Grid.ofRows
private theorem box17503_9_gram15_run0_eq : (box17503_9_gram14_left.bind (run row17503Orientation.signs 6 0xa241428042814081421084a1)) = box17503_9_gram15_run0 := by decide +kernel

private theorem box17503_9_gram15_run : box17503_9_gram14_left.bind (run row17503Orientation.signs 6 0xa241428042814081421084a1) = box17503_9_gram15_run0 :=
  box17503_9_gram15_run0_eq

private def box17503_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram15_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram15_left : Option (Grid 11) := box17503_9_gram15_leftRows.map Grid.ofRows
private theorem box17503_9_gram15_left_eq : splitChild? row17503Orientation.signs box17503_9_gram15_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram15_left := by decide +kernel

private def box17503_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram15_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram15_right : Option (Grid 11) := box17503_9_gram15_rightRows.map Grid.ofRows
private theorem box17503_9_gram15_right_eq : splitChild? row17503Orientation.signs box17503_9_gram15_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram15_right := by decide +kernel

private def box17503_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram15_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a497a182a172818271428082a5a984718387a184a1))).map Grid.toRows)
private def box17503_9_gram16_run0 : Option (Grid 11) := box17503_9_gram16_run0Rows.map Grid.ofRows
private theorem box17503_9_gram16_run0_eq : (box17503_9_gram15_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a497a182a172818271428082a5a984718387a184a1)) = box17503_9_gram16_run0 := by decide +kernel

private def box17503_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram16_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a497a182a1))).map Grid.toRows)
private def box17503_9_gram16_run8 : Option (Grid 11) := box17503_9_gram16_run8Rows.map Grid.ofRows
private theorem box17503_9_gram16_run8_eq : (box17503_9_gram16_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a497a182a1)) = box17503_9_gram16_run8 := by decide +kernel

private theorem box17503_9_gram16_run : box17503_9_gram15_left.bind (run row17503Orientation.signs 16 0x21a72187729682a5a28592a497a182a172818271428082a5a984718387a184a1) = box17503_9_gram16_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a72187729682a5a28592a497a182a172818271428082a5a984718387a184a1 box17503_9_gram16_run0_eq (box17503_9_gram16_run8_eq)

def box17503_9_gram16 : Tree 11 := .close 16 0x21a72187729682a5a28592a497a182a172818271428082a5a984718387a184a1
private theorem box17503_9_gram16_checked : box17503_9_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram16_run (by decide +kernel)

private def box17503_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram15_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1))).map Grid.toRows)
private def box17503_9_gram17_run0 : Option (Grid 11) := box17503_9_gram17_run0Rows.map Grid.ofRows
private theorem box17503_9_gram17_run0_eq : (box17503_9_gram15_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1)) = box17503_9_gram17_run0 := by decide +kernel

private theorem box17503_9_gram17_run : box17503_9_gram15_right.bind (run row17503Orientation.signs 8 0x312032a821a8a38782a5a28587a182a1) = box17503_9_gram17_run0 :=
  box17503_9_gram17_run0_eq

def box17503_9_gram17 : Tree 11 := .close 8 0x312032a821a8a38782a5a28587a182a1
private theorem box17503_9_gram17_checked : box17503_9_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram17_run (by decide +kernel)

def box17503_9_gram15 : Tree 11 := .split 6 0xa241428042814081421084a1 8 10 (-173368048372835) box17503_9_gram16 box17503_9_gram17
private theorem box17503_9_gram15_checked : box17503_9_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram15_run box17503_9_gram15_left_eq box17503_9_gram15_right_eq box17503_9_gram16_checked box17503_9_gram17_checked

private def box17503_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram14_right.bind (run row17503Orientation.signs 6 0xa081a0419041408184a14210))).map Grid.toRows)
private def box17503_9_gram18_run0 : Option (Grid 11) := box17503_9_gram18_run0Rows.map Grid.ofRows
private theorem box17503_9_gram18_run0_eq : (box17503_9_gram14_right.bind (run row17503Orientation.signs 6 0xa081a0419041408184a14210)) = box17503_9_gram18_run0 := by decide +kernel

private theorem box17503_9_gram18_run : box17503_9_gram14_right.bind (run row17503Orientation.signs 6 0xa081a0419041408184a14210) = box17503_9_gram18_run0 :=
  box17503_9_gram18_run0_eq

private def box17503_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram18_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram18_left : Option (Grid 11) := box17503_9_gram18_leftRows.map Grid.ofRows
private theorem box17503_9_gram18_left_eq : splitChild? row17503Orientation.signs box17503_9_gram18_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram18_left := by decide +kernel

private def box17503_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram18_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram18_right : Option (Grid 11) := box17503_9_gram18_rightRows.map Grid.ofRows
private theorem box17503_9_gram18_right_eq : splitChild? row17503Orientation.signs box17503_9_gram18_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram18_right := by decide +kernel

private def box17503_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram18_left.bind (run row17503Orientation.signs 1 0x84a0))).map Grid.toRows)
private def box17503_9_gram19_run0 : Option (Grid 11) := box17503_9_gram19_run0Rows.map Grid.ofRows
private theorem box17503_9_gram19_run0_eq : (box17503_9_gram18_left.bind (run row17503Orientation.signs 1 0x84a0)) = box17503_9_gram19_run0 := by decide +kernel

private theorem box17503_9_gram19_run : box17503_9_gram18_left.bind (run row17503Orientation.signs 1 0x84a0) = box17503_9_gram19_run0 :=
  box17503_9_gram19_run0_eq

private def box17503_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram19_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram19_left : Option (Grid 11) := box17503_9_gram19_leftRows.map Grid.ofRows
private theorem box17503_9_gram19_left_eq : splitChild? row17503Orientation.signs box17503_9_gram19_run0 0 0 1 8 (76568496231627) false = box17503_9_gram19_left := by decide +kernel

private def box17503_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram19_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram19_right : Option (Grid 11) := box17503_9_gram19_rightRows.map Grid.ofRows
private theorem box17503_9_gram19_right_eq : splitChild? row17503Orientation.signs box17503_9_gram19_run0 0 0 1 8 (76568496231627) true = box17503_9_gram19_right := by decide +kernel

private def box17503_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram19_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a2818271a241a980428021809184908487a1a08140818031))).map Grid.toRows)
private def box17503_9_gram20_run0 : Option (Grid 11) := box17503_9_gram20_run0Rows.map Grid.ofRows
private theorem box17503_9_gram20_run0_eq : (box17503_9_gram19_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a2818271a241a980428021809184908487a1a08140818031)) = box17503_9_gram20_run0 := by decide +kernel

private def box17503_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram20_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a2818271a241a980))).map Grid.toRows)
private def box17503_9_gram20_run8 : Option (Grid 11) := box17503_9_gram20_run8Rows.map Grid.ofRows
private theorem box17503_9_gram20_run8_eq : (box17503_9_gram20_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28597a192a182a1a2818271a241a980)) = box17503_9_gram20_run8 := by decide +kernel

private def box17503_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram20_run8.bind (run row17503Orientation.signs 4 0x21a72187729682a5))).map Grid.toRows)
private def box17503_9_gram20_run16 : Option (Grid 11) := box17503_9_gram20_run16Rows.map Grid.ofRows
private theorem box17503_9_gram20_run16_eq : (box17503_9_gram20_run8.bind (run row17503Orientation.signs 4 0x21a72187729682a5)) = box17503_9_gram20_run16 := by decide +kernel

private theorem box17503_9_gram20_run : box17503_9_gram19_left.bind (run row17503Orientation.signs 20 0x21a72187729682a5a28597a192a182a1a2818271a241a980428021809184908487a1a08140818031) = box17503_9_gram20_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a72187729682a5a28597a192a182a1a2818271a241a980428021809184908487a1a08140818031 box17503_9_gram20_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72187729682a5a28597a192a182a1a2818271a241a980 box17503_9_gram20_run8_eq (box17503_9_gram20_run16_eq))

def box17503_9_gram20 : Tree 11 := .close 20 0x21a72187729682a5a28597a192a182a1a2818271a241a980428021809184908487a1a08140818031
private theorem box17503_9_gram20_checked : box17503_9_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram20_run (by decide +kernel)

private def box17503_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram19_right.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a980428021809184908474a17481a08140818031))).map Grid.toRows)
private def box17503_9_gram21_run0 : Option (Grid 11) := box17503_9_gram21_run0Rows.map Grid.ofRows
private theorem box17503_9_gram21_run0_eq : (box17503_9_gram19_right.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a980428021809184908474a17481a08140818031)) = box17503_9_gram21_run0 := by decide +kernel

private def box17503_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram21_run0.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a9804280))).map Grid.toRows)
private def box17503_9_gram21_run8 : Option (Grid 11) := box17503_9_gram21_run8Rows.map Grid.ofRows
private theorem box17503_9_gram21_run8_eq : (box17503_9_gram21_run0.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a9804280)) = box17503_9_gram21_run8 := by decide +kernel

private def box17503_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram21_run8.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a4))).map Grid.toRows)
private def box17503_9_gram21_run16 : Option (Grid 11) := box17503_9_gram21_run16Rows.map Grid.ofRows
private theorem box17503_9_gram21_run16_eq : (box17503_9_gram21_run8.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a4)) = box17503_9_gram21_run16 := by decide +kernel

private def box17503_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram21_run16.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a980))).map Grid.toRows)
private def box17503_9_gram21_run24 : Option (Grid 11) := box17503_9_gram21_run24Rows.map Grid.ofRows
private theorem box17503_9_gram21_run24_eq : (box17503_9_gram21_run16.bind (run row17503Orientation.signs 8 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a980)) = box17503_9_gram21_run24 := by decide +kernel

private def box17503_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram21_run24.bind (run row17503Orientation.signs 7 0xa85282a1a271a280218082407296))).map Grid.toRows)
private def box17503_9_gram21_run32 : Option (Grid 11) := box17503_9_gram21_run32Rows.map Grid.ofRows
private theorem box17503_9_gram21_run32_eq : (box17503_9_gram21_run24.bind (run row17503Orientation.signs 7 0xa85282a1a271a280218082407296)) = box17503_9_gram21_run32 := by decide +kernel

private theorem box17503_9_gram21_run : box17503_9_gram19_right.bind (run row17503Orientation.signs 39 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a980428021809184908474a17481a08140818031) = box17503_9_gram21_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a980428021809184908474a17481a08140818031 box17503_9_gram21_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a9804280 box17503_9_gram21_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a4 box17503_9_gram21_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a980 box17503_9_gram21_run24_eq (box17503_9_gram21_run32_eq))))

def box17503_9_gram21 : Tree 11 := .close 39 0xa85282a1a271a280218082407296427682a5a28592a472a1a2718231a9804280218064203210729682a5a28592a49084825497a190a1904184a0a980428021809184908474a17481a08140818031
private theorem box17503_9_gram21_checked : box17503_9_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram21_run (by decide +kernel)

def box17503_9_gram19 : Tree 11 := .split 1 0x84a0 1 8 (76568496231627) box17503_9_gram20 box17503_9_gram21
private theorem box17503_9_gram19_checked : box17503_9_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram19_run box17503_9_gram19_left_eq box17503_9_gram19_right_eq box17503_9_gram20_checked box17503_9_gram21_checked

private def box17503_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram18_right.bind (run row17503Orientation.signs 2 0x82a542a1))).map Grid.toRows)
private def box17503_9_gram22_run0 : Option (Grid 11) := box17503_9_gram22_run0Rows.map Grid.ofRows
private theorem box17503_9_gram22_run0_eq : (box17503_9_gram18_right.bind (run row17503Orientation.signs 2 0x82a542a1)) = box17503_9_gram22_run0 := by decide +kernel

private theorem box17503_9_gram22_run : box17503_9_gram18_right.bind (run row17503Orientation.signs 2 0x82a542a1) = box17503_9_gram22_run0 :=
  box17503_9_gram22_run0_eq

private def box17503_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram22_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram22_left : Option (Grid 11) := box17503_9_gram22_leftRows.map Grid.ofRows
private theorem box17503_9_gram22_left_eq : splitChild? row17503Orientation.signs box17503_9_gram22_run0 0 0 1 8 (76568496231627) false = box17503_9_gram22_left := by decide +kernel

private def box17503_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram22_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram22_right : Option (Grid 11) := box17503_9_gram22_rightRows.map Grid.ofRows
private theorem box17503_9_gram22_right_eq : splitChild? row17503Orientation.signs box17503_9_gram22_run0 0 0 1 8 (76568496231627) true = box17503_9_gram22_right := by decide +kernel

private def box17503_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram22_left.bind (run row17503Orientation.signs 8 0x821021a882a5a285817387a182a18031))).map Grid.toRows)
private def box17503_9_gram23_run0 : Option (Grid 11) := box17503_9_gram23_run0Rows.map Grid.ofRows
private theorem box17503_9_gram23_run0_eq : (box17503_9_gram22_left.bind (run row17503Orientation.signs 8 0x821021a882a5a285817387a182a18031)) = box17503_9_gram23_run0 := by decide +kernel

private theorem box17503_9_gram23_run : box17503_9_gram22_left.bind (run row17503Orientation.signs 8 0x821021a882a5a285817387a182a18031) = box17503_9_gram23_run0 :=
  box17503_9_gram23_run0_eq

def box17503_9_gram23 : Tree 11 := .close 8 0x821021a882a5a285817387a182a18031
private theorem box17503_9_gram23_checked : box17503_9_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram23_run (by decide +kernel)

private def box17503_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram22_right.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321a98042802180a31070a8a08140818031))).map Grid.toRows)
private def box17503_9_gram24_run0 : Option (Grid 11) := box17503_9_gram24_run0Rows.map Grid.ofRows
private theorem box17503_9_gram24_run0_eq : (box17503_9_gram22_right.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321a98042802180a31070a8a08140818031)) = box17503_9_gram24_run0 := by decide +kernel

private def box17503_9_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram24_run0.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321))).map Grid.toRows)
private def box17503_9_gram24_run8 : Option (Grid 11) := box17503_9_gram24_run8Rows.map Grid.ofRows
private theorem box17503_9_gram24_run8_eq : (box17503_9_gram24_run0.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321)) = box17503_9_gram24_run8 := by decide +kernel

private def box17503_9_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram24_run8.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a8))).map Grid.toRows)
private def box17503_9_gram24_run16 : Option (Grid 11) := box17503_9_gram24_run16Rows.map Grid.ofRows
private theorem box17503_9_gram24_run16_eq : (box17503_9_gram24_run8.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a8)) = box17503_9_gram24_run16 := by decide +kernel

private def box17503_9_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram24_run16.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a1))).map Grid.toRows)
private def box17503_9_gram24_run24 : Option (Grid 11) := box17503_9_gram24_run24Rows.map Grid.ofRows
private theorem box17503_9_gram24_run24_eq : (box17503_9_gram24_run16.bind (run row17503Orientation.signs 8 0x321032a8219821a77296927682a5a28581a29182976282a172a1)) = box17503_9_gram24_run24 := by decide +kernel

private def box17503_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram24_run24.bind (run row17503Orientation.signs 5 0x321032a8219821a77296))).map Grid.toRows)
private def box17503_9_gram24_run32 : Option (Grid 11) := box17503_9_gram24_run32Rows.map Grid.ofRows
private theorem box17503_9_gram24_run32_eq : (box17503_9_gram24_run24.bind (run row17503Orientation.signs 5 0x321032a8219821a77296)) = box17503_9_gram24_run32 := by decide +kernel

private theorem box17503_9_gram24_run : box17503_9_gram22_right.bind (run row17503Orientation.signs 37 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321a98042802180a31070a8a08140818031) = box17503_9_gram24_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321a98042802180a31070a8a08140818031 box17503_9_gram24_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321 box17503_9_gram24_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a8 box17503_9_gram24_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a8219821a77296927682a5a28581a29182976282a172a1 box17503_9_gram24_run24_eq (box17503_9_gram24_run32_eq))))

def box17503_9_gram24 : Tree 11 := .close 37 0x321032a8219821a77296927682a5a28581a29182976282a172a19281a821a32182a0a2802180321021a882a5a28592a4a07382a1a381a241a321a98042802180a31070a8a08140818031
private theorem box17503_9_gram24_checked : box17503_9_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram24_run (by decide +kernel)

def box17503_9_gram22 : Tree 11 := .split 2 0x82a542a1 1 8 (76568496231627) box17503_9_gram23 box17503_9_gram24
private theorem box17503_9_gram22_checked : box17503_9_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram22_run box17503_9_gram22_left_eq box17503_9_gram22_right_eq box17503_9_gram23_checked box17503_9_gram24_checked

def box17503_9_gram18 : Tree 11 := .split 6 0xa081a0419041408184a14210 8 10 (-173368048372835) box17503_9_gram19 box17503_9_gram22
private theorem box17503_9_gram18_checked : box17503_9_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram18_run box17503_9_gram18_left_eq box17503_9_gram18_right_eq box17503_9_gram19_checked box17503_9_gram22_checked

def box17503_9_gram14 : Tree 11 := .split 7 0x408184a0a0414081218084a18031 1 10 (72774703502950) box17503_9_gram15 box17503_9_gram18
private theorem box17503_9_gram14_checked : box17503_9_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram14_run box17503_9_gram14_left_eq box17503_9_gram14_right_eq box17503_9_gram15_checked box17503_9_gram18_checked

def box17503_9_gram10 : Tree 11 := .split 7 0x82a5a28582a5a28582a5a28582a5 1 8 (52178918559892) box17503_9_gram11 box17503_9_gram14
private theorem box17503_9_gram10_checked : box17503_9_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram10_run box17503_9_gram10_left_eq box17503_9_gram10_right_eq box17503_9_gram11_checked box17503_9_gram14_checked

private theorem box17503_9_gram25_run : box17503_9_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram9_right

private def box17503_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram9_right 0 0 1 8 (52178918559892) false).map Grid.toRows)
private def box17503_9_gram25_left : Option (Grid 11) := box17503_9_gram25_leftRows.map Grid.ofRows
private theorem box17503_9_gram25_left_eq : splitChild? row17503Orientation.signs box17503_9_gram9_right 0 0 1 8 (52178918559892) false = box17503_9_gram25_left := by decide +kernel

private def box17503_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram9_right 0 0 1 8 (52178918559892) true).map Grid.toRows)
private def box17503_9_gram25_right : Option (Grid 11) := box17503_9_gram25_rightRows.map Grid.ofRows
private theorem box17503_9_gram25_right_eq : splitChild? row17503Orientation.signs box17503_9_gram9_right 0 0 1 8 (52178918559892) true = box17503_9_gram25_right := by decide +kernel

private def box17503_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram25_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_9_gram26_run0 : Option (Grid 11) := box17503_9_gram26_run0Rows.map Grid.ofRows
private theorem box17503_9_gram26_run0_eq : (box17503_9_gram25_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_9_gram26_run0 := by decide +kernel

private theorem box17503_9_gram26_run : box17503_9_gram25_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_9_gram26_run0 :=
  box17503_9_gram26_run0_eq

def box17503_9_gram26 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_9_gram26_checked : box17503_9_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram26_run (by decide +kernel)

private def box17503_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram25_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_9_gram27_run0 : Option (Grid 11) := box17503_9_gram27_run0Rows.map Grid.ofRows
private theorem box17503_9_gram27_run0_eq : (box17503_9_gram25_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_9_gram27_run0 := by decide +kernel

private theorem box17503_9_gram27_run : box17503_9_gram25_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_9_gram27_run0 :=
  box17503_9_gram27_run0_eq

private def box17503_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram27_run0 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram27_left : Option (Grid 11) := box17503_9_gram27_leftRows.map Grid.ofRows
private theorem box17503_9_gram27_left_eq : splitChild? row17503Orientation.signs box17503_9_gram27_run0 0 0 1 10 (72774703502950) false = box17503_9_gram27_left := by decide +kernel

private def box17503_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram27_run0 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram27_right : Option (Grid 11) := box17503_9_gram27_rightRows.map Grid.ofRows
private theorem box17503_9_gram27_right_eq : splitChild? row17503Orientation.signs box17503_9_gram27_run0 0 0 1 10 (72774703502950) true = box17503_9_gram27_right := by decide +kernel

private def box17503_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram27_left.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_9_gram28_run0 : Option (Grid 11) := box17503_9_gram28_run0Rows.map Grid.ofRows
private theorem box17503_9_gram28_run0_eq : (box17503_9_gram27_left.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_9_gram28_run0 := by decide +kernel

private theorem box17503_9_gram28_run : box17503_9_gram27_left.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_9_gram28_run0 :=
  box17503_9_gram28_run0_eq

def box17503_9_gram28 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_9_gram28_checked : box17503_9_gram28.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram28_run (by decide +kernel)

private def box17503_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram27_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_9_gram29_run0 : Option (Grid 11) := box17503_9_gram29_run0Rows.map Grid.ofRows
private theorem box17503_9_gram29_run0_eq : (box17503_9_gram27_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_9_gram29_run0 := by decide +kernel

private theorem box17503_9_gram29_run : box17503_9_gram27_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_9_gram29_run0 :=
  box17503_9_gram29_run0_eq

private def box17503_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram29_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram29_left : Option (Grid 11) := box17503_9_gram29_leftRows.map Grid.ofRows
private theorem box17503_9_gram29_left_eq : splitChild? row17503Orientation.signs box17503_9_gram29_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram29_left := by decide +kernel

private def box17503_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram29_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram29_right : Option (Grid 11) := box17503_9_gram29_rightRows.map Grid.ofRows
private theorem box17503_9_gram29_right_eq : splitChild? row17503Orientation.signs box17503_9_gram29_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram29_right := by decide +kernel

private def box17503_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram29_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_9_gram30_run0 : Option (Grid 11) := box17503_9_gram30_run0Rows.map Grid.ofRows
private theorem box17503_9_gram30_run0_eq : (box17503_9_gram29_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_9_gram30_run0 := by decide +kernel

private theorem box17503_9_gram30_run : box17503_9_gram29_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_9_gram30_run0 :=
  box17503_9_gram30_run0_eq

private def box17503_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram30_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram30_left : Option (Grid 11) := box17503_9_gram30_leftRows.map Grid.ofRows
private theorem box17503_9_gram30_left_eq : splitChild? row17503Orientation.signs box17503_9_gram30_run0 0 0 1 8 (76568496231627) false = box17503_9_gram30_left := by decide +kernel

private def box17503_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram30_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram30_right : Option (Grid 11) := box17503_9_gram30_rightRows.map Grid.ofRows
private theorem box17503_9_gram30_right_eq : splitChild? row17503Orientation.signs box17503_9_gram30_run0 0 0 1 8 (76568496231627) true = box17503_9_gram30_right := by decide +kernel

private def box17503_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram30_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_9_gram31_run0 : Option (Grid 11) := box17503_9_gram31_run0Rows.map Grid.ofRows
private theorem box17503_9_gram31_run0_eq : (box17503_9_gram30_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_9_gram31_run0 := by decide +kernel

private theorem box17503_9_gram31_run : box17503_9_gram30_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_9_gram31_run0 :=
  box17503_9_gram31_run0_eq

def box17503_9_gram31 : Tree 11 := .close 2 0x87a18731
private theorem box17503_9_gram31_checked : box17503_9_gram31.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram31_run (by decide +kernel)

private def box17503_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram30_right.bind (run row17503Orientation.signs 8 0x50a25082a081803182a0a087a2857083817387a182a1218050a887a3a381a0818031))).map Grid.toRows)
private def box17503_9_gram32_run0 : Option (Grid 11) := box17503_9_gram32_run0Rows.map Grid.ofRows
private theorem box17503_9_gram32_run0_eq : (box17503_9_gram30_right.bind (run row17503Orientation.signs 8 0x50a25082a081803182a0a087a2857083817387a182a1218050a887a3a381a0818031)) = box17503_9_gram32_run0 := by decide +kernel

private def box17503_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram32_run0.bind (run row17503Orientation.signs 8 0x50a25082a081803182a0a087a28570838173))).map Grid.toRows)
private def box17503_9_gram32_run8 : Option (Grid 11) := box17503_9_gram32_run8Rows.map Grid.ofRows
private theorem box17503_9_gram32_run8_eq : (box17503_9_gram32_run0.bind (run row17503Orientation.signs 8 0x50a25082a081803182a0a087a28570838173)) = box17503_9_gram32_run8 := by decide +kernel

private def box17503_9_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram32_run8.bind (run row17503Orientation.signs 1 0x50a2))).map Grid.toRows)
private def box17503_9_gram32_run16 : Option (Grid 11) := box17503_9_gram32_run16Rows.map Grid.ofRows
private theorem box17503_9_gram32_run16_eq : (box17503_9_gram32_run8.bind (run row17503Orientation.signs 1 0x50a2)) = box17503_9_gram32_run16 := by decide +kernel

private theorem box17503_9_gram32_run : box17503_9_gram30_right.bind (run row17503Orientation.signs 17 0x50a25082a081803182a0a087a2857083817387a182a1218050a887a3a381a0818031) = box17503_9_gram32_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x50a25082a081803182a0a087a2857083817387a182a1218050a887a3a381a0818031 box17503_9_gram32_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x50a25082a081803182a0a087a28570838173 box17503_9_gram32_run8_eq (box17503_9_gram32_run16_eq))

def box17503_9_gram32 : Tree 11 := .close 17 0x50a25082a081803182a0a087a2857083817387a182a1218050a887a3a381a0818031
private theorem box17503_9_gram32_checked : box17503_9_gram32.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram32_run (by decide +kernel)

def box17503_9_gram30 : Tree 11 := .split 2 0x82a5a285 1 8 (76568496231627) box17503_9_gram31 box17503_9_gram32
private theorem box17503_9_gram30_checked : box17503_9_gram30.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram30_run box17503_9_gram30_left_eq box17503_9_gram30_right_eq box17503_9_gram31_checked box17503_9_gram32_checked

private def box17503_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram29_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram33_run0 : Option (Grid 11) := box17503_9_gram33_run0Rows.map Grid.ofRows
private theorem box17503_9_gram33_run0_eq : (box17503_9_gram29_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram33_run0 := by decide +kernel

private theorem box17503_9_gram33_run : box17503_9_gram29_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram33_run0 :=
  box17503_9_gram33_run0_eq

def box17503_9_gram33 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram33_checked : box17503_9_gram33.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram33_run (by decide +kernel)

def box17503_9_gram29 : Tree 11 := .split 2 0xa371a041 8 10 (-123071375937893) box17503_9_gram30 box17503_9_gram33
private theorem box17503_9_gram29_checked : box17503_9_gram29.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram29_run box17503_9_gram29_left_eq box17503_9_gram29_right_eq box17503_9_gram30_checked box17503_9_gram33_checked

def box17503_9_gram27 : Tree 11 := .split 2 0x408184a1 1 10 (72774703502950) box17503_9_gram28 box17503_9_gram29
private theorem box17503_9_gram27_checked : box17503_9_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram27_run box17503_9_gram27_left_eq box17503_9_gram27_right_eq box17503_9_gram28_checked box17503_9_gram29_checked

def box17503_9_gram25 : Tree 11 := .split 0 0x0 1 8 (52178918559892) box17503_9_gram26 box17503_9_gram27
private theorem box17503_9_gram25_checked : box17503_9_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram25_run box17503_9_gram25_left_eq box17503_9_gram25_right_eq box17503_9_gram26_checked box17503_9_gram27_checked

def box17503_9_gram9 : Tree 11 := .split 0 0x0 8 10 (-148219712155364) box17503_9_gram10 box17503_9_gram25
private theorem box17503_9_gram9_checked : box17503_9_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram9_run box17503_9_gram9_left_eq box17503_9_gram9_right_eq box17503_9_gram10_checked box17503_9_gram25_checked

def box17503_9_gram3 : Tree 11 := .split 1 0x8731 1 10 (47626367285479) box17503_9_gram4 box17503_9_gram9
theorem box17503_9_gram3_checked : box17503_9_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram3_run box17503_9_gram3_left_eq box17503_9_gram3_right_eq box17503_9_gram4_checked box17503_9_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
