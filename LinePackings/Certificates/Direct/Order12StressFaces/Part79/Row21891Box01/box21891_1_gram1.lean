module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box01.Bounds

/-! # Gram checks for row 21891 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram0_left.bind (run row21891Orientation.signs 14 0x2153321095a62153213032102153a341213032102153a14243515420))).map Grid.toRows)
private def box21891_1_gram1_run0 : Option (Grid 12) := box21891_1_gram1_run0Rows.map Grid.ofRows
private theorem box21891_1_gram1_run0_eq : (box21891_1_gram0_left.bind (run row21891Orientation.signs 14 0x2153321095a62153213032102153a341213032102153a14243515420)) = box21891_1_gram1_run0 := by decide +kernel

private theorem box21891_1_gram1_run : box21891_1_gram0_left.bind (run row21891Orientation.signs 14 0x2153321095a62153213032102153a341213032102153a14243515420) = box21891_1_gram1_run0 :=
  box21891_1_gram1_run0_eq

private def box21891_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram1_run0 0 0 2 4 (-144887154651154) false).map Grid.toRows)
private def box21891_1_gram1_left : Option (Grid 12) := box21891_1_gram1_leftRows.map Grid.ofRows
private theorem box21891_1_gram1_left_eq : splitChild? row21891Orientation.signs box21891_1_gram1_run0 0 0 2 4 (-144887154651154) false = box21891_1_gram1_left := by decide +kernel

private def box21891_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram1_run0 0 0 2 4 (-144887154651154) true).map Grid.toRows)
private def box21891_1_gram1_right : Option (Grid 12) := box21891_1_gram1_rightRows.map Grid.ofRows
private theorem box21891_1_gram1_right_eq : splitChild? row21891Orientation.signs box21891_1_gram1_run0 0 0 2 4 (-144887154651154) true = box21891_1_gram1_right := by decide +kernel

private def box21891_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram1_left.bind (run row21891Orientation.signs 4 0xa0515021a142a042))).map Grid.toRows)
private def box21891_1_gram2_run0 : Option (Grid 12) := box21891_1_gram2_run0Rows.map Grid.ofRows
private theorem box21891_1_gram2_run0_eq : (box21891_1_gram1_left.bind (run row21891Orientation.signs 4 0xa0515021a142a042)) = box21891_1_gram2_run0 := by decide +kernel

private theorem box21891_1_gram2_run : box21891_1_gram1_left.bind (run row21891Orientation.signs 4 0xa0515021a142a042) = box21891_1_gram2_run0 :=
  box21891_1_gram2_run0_eq

def box21891_1_gram2 : Tree 12 := .close 4 0xa0515021a142a042
private theorem box21891_1_gram2_checked : box21891_1_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram2_run (by decide +kernel)

private def box21891_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042))).map Grid.toRows)
private def box21891_1_gram3_run0 : Option (Grid 12) := box21891_1_gram3_run0Rows.map Grid.ofRows
private theorem box21891_1_gram3_run0_eq : (box21891_1_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042)) = box21891_1_gram3_run0 := by decide +kernel

private theorem box21891_1_gram3_run : box21891_1_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042) = box21891_1_gram3_run0 :=
  box21891_1_gram3_run0_eq

private def box21891_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram3_run0 0 0 1 2 (77388515825662) false).map Grid.toRows)
private def box21891_1_gram3_left : Option (Grid 12) := box21891_1_gram3_leftRows.map Grid.ofRows
private theorem box21891_1_gram3_left_eq : splitChild? row21891Orientation.signs box21891_1_gram3_run0 0 0 1 2 (77388515825662) false = box21891_1_gram3_left := by decide +kernel

private def box21891_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram3_run0 0 0 1 2 (77388515825662) true).map Grid.toRows)
private def box21891_1_gram3_right : Option (Grid 12) := box21891_1_gram3_rightRows.map Grid.ofRows
private theorem box21891_1_gram3_right_eq : splitChild? row21891Orientation.signs box21891_1_gram3_run0 0 0 1 2 (77388515825662) true = box21891_1_gram3_right := by decide +kernel

private def box21891_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram3_left.bind (run row21891Orientation.signs 16 0xa24032102153a1428271a05173215321702132102153a1427051532150213210))).map Grid.toRows)
private def box21891_1_gram4_run0 : Option (Grid 12) := box21891_1_gram4_run0Rows.map Grid.ofRows
private theorem box21891_1_gram4_run0_eq : (box21891_1_gram3_left.bind (run row21891Orientation.signs 16 0xa24032102153a1428271a05173215321702132102153a1427051532150213210)) = box21891_1_gram4_run0 := by decide +kernel

private theorem box21891_1_gram4_run : box21891_1_gram3_left.bind (run row21891Orientation.signs 16 0xa24032102153a1428271a05173215321702132102153a1427051532150213210) = box21891_1_gram4_run0 :=
  box21891_1_gram4_run0_eq

private def box21891_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram4_run0 0 0 2 4 (-124798813073824) false).map Grid.toRows)
private def box21891_1_gram4_left : Option (Grid 12) := box21891_1_gram4_leftRows.map Grid.ofRows
private theorem box21891_1_gram4_left_eq : splitChild? row21891Orientation.signs box21891_1_gram4_run0 0 0 2 4 (-124798813073824) false = box21891_1_gram4_left := by decide +kernel

private def box21891_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram4_run0 0 0 2 4 (-124798813073824) true).map Grid.toRows)
private def box21891_1_gram4_right : Option (Grid 12) := box21891_1_gram4_rightRows.map Grid.ofRows
private theorem box21891_1_gram4_right_eq : splitChild? row21891Orientation.signs box21891_1_gram4_run0 0 0 2 4 (-124798813073824) true = box21891_1_gram4_right := by decide +kernel

private def box21891_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram4_left.bind (run row21891Orientation.signs 32 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4a67461746072a83286718271a3217021a960a7609760a940a6409540a24071a4a051a7609460a640617497647064867261726072a7627642a142a04270425421))).map Grid.toRows)
private def box21891_1_gram5_run0 : Option (Grid 12) := box21891_1_gram5_run0Rows.map Grid.ofRows
private theorem box21891_1_gram5_run0_eq : (box21891_1_gram4_left.bind (run row21891Orientation.signs 32 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4a67461746072a83286718271a3217021a960a7609760a940a6409540a24071a4a051a7609460a640617497647064867261726072a7627642a142a04270425421)) = box21891_1_gram5_run0 := by decide +kernel

private def box21891_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram5_run0.bind (run row21891Orientation.signs 24 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4))).map Grid.toRows)
private def box21891_1_gram5_run32 : Option (Grid 12) := box21891_1_gram5_run32Rows.map Grid.ofRows
private theorem box21891_1_gram5_run32_eq : (box21891_1_gram5_run0.bind (run row21891Orientation.signs 24 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4)) = box21891_1_gram5_run32 := by decide +kernel

private theorem box21891_1_gram5_run : box21891_1_gram4_left.bind (run row21891Orientation.signs 56 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4a67461746072a83286718271a3217021a960a7609760a940a6409540a24071a4a051a7609460a640617497647064867261726072a7627642a142a04270425421) = box21891_1_gram5_run32 :=
  run_from_eq row21891Orientation.signs 32 24 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4a67461746072a83286718271a3217021a960a7609760a940a6409540a24071a4a051a7609460a640617497647064867261726072a7627642a142a04270425421 box21891_1_gram5_run0_eq (box21891_1_gram5_run32_eq)

def box21891_1_gram5 : Tree 12 := .close 56 0x9076607297819871702198baa8b9a9b8917571a49783a832827198617321a960a7609760a64098ba86bab6a9917571a4a67461746072a83286718271a3217021a960a7609760a940a6409540a24071a4a051a7609460a640617497647064867261726072a7627642a142a04270425421
private theorem box21891_1_gram5_checked : box21891_1_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram5_run (by decide +kernel)

private def box21891_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram4_right.bind (run row21891Orientation.signs 12 0xa94094606072a960706486724372607297627642a0429240))).map Grid.toRows)
private def box21891_1_gram6_run0 : Option (Grid 12) := box21891_1_gram6_run0Rows.map Grid.ofRows
private theorem box21891_1_gram6_run0_eq : (box21891_1_gram4_right.bind (run row21891Orientation.signs 12 0xa94094606072a960706486724372607297627642a0429240)) = box21891_1_gram6_run0 := by decide +kernel

private theorem box21891_1_gram6_run : box21891_1_gram4_right.bind (run row21891Orientation.signs 12 0xa94094606072a960706486724372607297627642a0429240) = box21891_1_gram6_run0 :=
  box21891_1_gram6_run0_eq

private def box21891_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram6_run0 0 0 1 2 (61636226976986) false).map Grid.toRows)
private def box21891_1_gram6_left : Option (Grid 12) := box21891_1_gram6_leftRows.map Grid.ofRows
private theorem box21891_1_gram6_left_eq : splitChild? row21891Orientation.signs box21891_1_gram6_run0 0 0 1 2 (61636226976986) false = box21891_1_gram6_left := by decide +kernel

private def box21891_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram6_run0 0 0 1 2 (61636226976986) true).map Grid.toRows)
private def box21891_1_gram6_right : Option (Grid 12) := box21891_1_gram6_rightRows.map Grid.ofRows
private theorem box21891_1_gram6_right_eq : splitChild? row21891Orientation.signs box21891_1_gram6_run0 0 0 1 2 (61636226976986) true = box21891_1_gram6_right := by decide +kernel

private def box21891_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram6_left.bind (run row21891Orientation.signs 32 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba71647064a15497839853a253215395439143904361726072a34273427142a83285325432813270328271a351435132515421a321732153214321502140213210))).map Grid.toRows)
private def box21891_1_gram7_run0 : Option (Grid 12) := box21891_1_gram7_run0Rows.map Grid.ofRows
private theorem box21891_1_gram7_run0_eq : (box21891_1_gram6_left.bind (run row21891Orientation.signs 32 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba71647064a15497839853a253215395439143904361726072a34273427142a83285325432813270328271a351435132515421a321732153214321502140213210)) = box21891_1_gram7_run0 := by decide +kernel

private def box21891_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram7_run0.bind (run row21891Orientation.signs 17 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba))).map Grid.toRows)
private def box21891_1_gram7_run32 : Option (Grid 12) := box21891_1_gram7_run32Rows.map Grid.ofRows
private theorem box21891_1_gram7_run32_eq : (box21891_1_gram7_run0.bind (run row21891Orientation.signs 17 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba)) = box21891_1_gram7_run32 := by decide +kernel

private theorem box21891_1_gram7_run : box21891_1_gram6_left.bind (run row21891Orientation.signs 49 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba71647064a15497839853a253215395439143904361726072a34273427142a83285325432813270328271a351435132515421a321732153214321502140213210) = box21891_1_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba71647064a15497839853a253215395439143904361726072a34273427142a83285325432813270328271a351435132515421a321732153214321502140213210 box21891_1_gram7_run0_eq (box21891_1_gram7_run32_eq)

def box21891_1_gram7 : Tree 12 := .close 49 0xa8b9a9b89873a832978198718271a351a3217321a96097602150a6405310321098ba71647064a15497839853a253215395439143904361726072a34273427142a83285325432813270328271a351435132515421a321732153214321502140213210
private theorem box21891_1_gram7_checked : box21891_1_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram7_run (by decide +kernel)

private def box21891_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram6_right.bind (run row21891Orientation.signs 32 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba86939861a821a960a64098ba86bab6a9a25360728671a051a821a321a960a64070649163a2536372617260729762a342a14280328271a32173214321702192303210))).map Grid.toRows)
private def box21891_1_gram8_run0 : Option (Grid 12) := box21891_1_gram8_run0Rows.map Grid.ofRows
private theorem box21891_1_gram8_run0_eq : (box21891_1_gram6_right.bind (run row21891Orientation.signs 32 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba86939861a821a960a64098ba86bab6a9a25360728671a051a821a321a960a64070649163a2536372617260729762a342a14280328271a32173214321702192303210)) = box21891_1_gram8_run0 := by decide +kernel

private def box21891_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram8_run0.bind (run row21891Orientation.signs 17 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba8693))).map Grid.toRows)
private def box21891_1_gram8_run32 : Option (Grid 12) := box21891_1_gram8_run32Rows.map Grid.ofRows
private theorem box21891_1_gram8_run32_eq : (box21891_1_gram8_run0.bind (run row21891Orientation.signs 17 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba8693)) = box21891_1_gram8_run32 := by decide +kernel

private theorem box21891_1_gram8_run : box21891_1_gram6_right.bind (run row21891Orientation.signs 49 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba86939861a821a960a64098ba86bab6a9a25360728671a051a821a321a960a64070649163a2536372617260729762a342a14280328271a32173214321702192303210) = box21891_1_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba86939861a821a960a64098ba86bab6a9a25360728671a051a821a321a960a64070649163a2536372617260729762a342a14280328271a32173214321702192303210 box21891_1_gram8_run0_eq (box21891_1_gram8_run32_eq)

def box21891_1_gram8 : Tree 12 := .close 49 0x97819860976098ba86baa8b9b6a9a9b880a68693986098baa8b98693986098ba86939861a821a960a64098ba86bab6a9a25360728671a051a821a321a960a64070649163a2536372617260729762a342a14280328271a32173214321702192303210
private theorem box21891_1_gram8_checked : box21891_1_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram8_run (by decide +kernel)

def box21891_1_gram6 : Tree 12 := .split 12 0xa94094606072a960706486724372607297627642a0429240 1 2 (61636226976986) box21891_1_gram7 box21891_1_gram8
private theorem box21891_1_gram6_checked : box21891_1_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram6_run box21891_1_gram6_left_eq box21891_1_gram6_right_eq box21891_1_gram7_checked box21891_1_gram8_checked

def box21891_1_gram4 : Tree 12 := .split 16 0xa24032102153a1428271a05173215321702132102153a1427051532150213210 2 4 (-124798813073824) box21891_1_gram5 box21891_1_gram6
private theorem box21891_1_gram4_checked : box21891_1_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box21891_1_gram4_run box21891_1_gram4_left_eq box21891_1_gram4_right_eq box21891_1_gram5_checked box21891_1_gram6_checked

private def box21891_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram3_right.bind (run row21891Orientation.signs 32 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a32153214321702150219460a94021303210b6a9437260727021a9609460a940213032107064a2536072a341702121303210a1428271a05170514321502121303210))).map Grid.toRows)
private def box21891_1_gram9_run0 : Option (Grid 12) := box21891_1_gram9_run0Rows.map Grid.ofRows
private theorem box21891_1_gram9_run0_eq : (box21891_1_gram3_right.bind (run row21891Orientation.signs 32 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a32153214321702150219460a94021303210b6a9437260727021a9609460a940213032107064a2536072a341702121303210a1428271a05170514321502121303210)) = box21891_1_gram9_run0 := by decide +kernel

private def box21891_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram9_run0.bind (run row21891Orientation.signs 32 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a321))).map Grid.toRows)
private def box21891_1_gram9_run32 : Option (Grid 12) := box21891_1_gram9_run32Rows.map Grid.ofRows
private theorem box21891_1_gram9_run32_eq : (box21891_1_gram9_run0.bind (run row21891Orientation.signs 32 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a321)) = box21891_1_gram9_run32 := by decide +kernel

private def box21891_1_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram9_run32.bind (run row21891Orientation.signs 13 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271))).map Grid.toRows)
private def box21891_1_gram9_run64 : Option (Grid 12) := box21891_1_gram9_run64Rows.map Grid.ofRows
private theorem box21891_1_gram9_run64_eq : (box21891_1_gram9_run32.bind (run row21891Orientation.signs 13 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271)) = box21891_1_gram9_run64 := by decide +kernel

private theorem box21891_1_gram9_run : box21891_1_gram3_right.bind (run row21891Orientation.signs 77 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a32153214321702150219460a94021303210b6a9437260727021a9609460a940213032107064a2536072a341702121303210a1428271a05170514321502121303210) = box21891_1_gram9_run64 :=
  run_from_eq row21891Orientation.signs 32 45 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a32153214321702150219460a94021303210b6a9437260727021a9609460a940213032107064a2536072a341702121303210a1428271a05170514321502121303210 box21891_1_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 13 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a321 box21891_1_gram9_run32_eq (box21891_1_gram9_run64_eq))

private def box21891_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram9_run64 0 0 2 4 (-124798813073824) false).map Grid.toRows)
private def box21891_1_gram9_left : Option (Grid 12) := box21891_1_gram9_leftRows.map Grid.ofRows
private theorem box21891_1_gram9_left_eq : splitChild? row21891Orientation.signs box21891_1_gram9_run64 0 0 2 4 (-124798813073824) false = box21891_1_gram9_left := by decide +kernel

private def box21891_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_1_gram9_run64 0 0 2 4 (-124798813073824) true).map Grid.toRows)
private def box21891_1_gram9_right : Option (Grid 12) := box21891_1_gram9_rightRows.map Grid.ofRows
private theorem box21891_1_gram9_right_eq : splitChild? row21891Orientation.signs box21891_1_gram9_run64 0 0 2 4 (-124798813073824) true = box21891_1_gram9_right := by decide +kernel

private def box21891_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram9_left.bind (run row21891Orientation.signs 32 0xb683b6a2b3a263a286727642869198718671827197614231b69082bab2a6b0a671a4a67498a3b283b083a2539143b3a243a261726072a76297627642a342a0427042a732a341a2414031a8214321))).map Grid.toRows)
private def box21891_1_gram10_run0 : Option (Grid 12) := box21891_1_gram10_run0Rows.map Grid.ofRows
private theorem box21891_1_gram10_run0_eq : (box21891_1_gram9_left.bind (run row21891Orientation.signs 32 0xb683b6a2b3a263a286727642869198718671827197614231b69082bab2a6b0a671a4a67498a3b283b083a2539143b3a243a261726072a76297627642a342a0427042a732a341a2414031a8214321)) = box21891_1_gram10_run0 := by decide +kernel

private def box21891_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram10_run0.bind (run row21891Orientation.signs 7 0xb683b6a2b3a263a2867276428691))).map Grid.toRows)
private def box21891_1_gram10_run32 : Option (Grid 12) := box21891_1_gram10_run32Rows.map Grid.ofRows
private theorem box21891_1_gram10_run32_eq : (box21891_1_gram10_run0.bind (run row21891Orientation.signs 7 0xb683b6a2b3a263a2867276428691)) = box21891_1_gram10_run32 := by decide +kernel

private theorem box21891_1_gram10_run : box21891_1_gram9_left.bind (run row21891Orientation.signs 39 0xb683b6a2b3a263a286727642869198718671827197614231b69082bab2a6b0a671a4a67498a3b283b083a2539143b3a243a261726072a76297627642a342a0427042a732a341a2414031a8214321) = box21891_1_gram10_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0xb683b6a2b3a263a286727642869198718671827197614231b69082bab2a6b0a671a4a67498a3b283b083a2539143b3a243a261726072a76297627642a342a0427042a732a341a2414031a8214321 box21891_1_gram10_run0_eq (box21891_1_gram10_run32_eq)

def box21891_1_gram10 : Tree 12 := .close 39 0xb683b6a2b3a263a286727642869198718671827197614231b69082bab2a6b0a671a4a67498a3b283b083a2539143b3a243a261726072a76297627642a342a0427042a732a341a2414031a8214321
private theorem box21891_1_gram10_checked : box21891_1_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box21891_1_gram10_run (by decide +kernel)

private def box21891_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_1_gram9_right.bind (run row21891Orientation.signs 23 0x90baa0b9b0a6b083b3a26072803282717021a960b6a9a9b6b2a671a4a6747064b283b3a26072a7627642a0427042))).map Grid.toRows)
private def box21891_1_gram11_run0 : Option (Grid 12) := box21891_1_gram11_run0Rows.map Grid.ofRows
private theorem box21891_1_gram11_run0_eq : (box21891_1_gram9_right.bind (run row21891Orientation.signs 23 0x90baa0b9b0a6b083b3a26072803282717021a960b6a9a9b6b2a671a4a6747064b283b3a26072a7627642a0427042)) = box21891_1_gram11_run0 := by decide +kernel

private theorem box21891_1_gram11_run : box21891_1_gram9_right.bind (run row21891Orientation.signs 23 0x90baa0b9b0a6b083b3a26072803282717021a960b6a9a9b6b2a671a4a6747064b283b3a26072a7627642a0427042) = box21891_1_gram11_run0 :=
  box21891_1_gram11_run0_eq

def box21891_1_gram11 : Tree 12 := .close 23 0x90baa0b9b0a6b083b3a26072803282717021a960b6a9a9b6b2a671a4a6747064b283b3a26072a7627642a0427042
private theorem box21891_1_gram11_checked : box21891_1_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box21891_1_gram11_run (by decide +kernel)

def box21891_1_gram9 : Tree 12 := .split 77 0xb6a9b2a6b283b3a2a940b6a9b2a6b283b3a2a732813280328271a9609460a940b6a9b2a6b283a253b3a2607281328271a3418231403173214321a9609460a9403210b6a9b2a67064a253437260728132a051a34182314031a32153214321702150219460a94021303210b6a9437260727021a9609460a940213032107064a2536072a341702121303210a1428271a05170514321502121303210 2 4 (-124798813073824) box21891_1_gram10 box21891_1_gram11
private theorem box21891_1_gram9_checked : box21891_1_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram9_run box21891_1_gram9_left_eq box21891_1_gram9_right_eq box21891_1_gram10_checked box21891_1_gram11_checked

def box21891_1_gram3 : Tree 12 := .split 2 0x7642a042 1 2 (77388515825662) box21891_1_gram4 box21891_1_gram9
private theorem box21891_1_gram3_checked : box21891_1_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box21891_1_gram3_run box21891_1_gram3_left_eq box21891_1_gram3_right_eq box21891_1_gram4_checked box21891_1_gram9_checked

def box21891_1_gram1 : Tree 12 := .split 14 0x2153321095a62153213032102153a341213032102153a14243515420 2 4 (-144887154651154) box21891_1_gram2 box21891_1_gram3
theorem box21891_1_gram1_checked : box21891_1_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_1_gram1_run box21891_1_gram1_left_eq box21891_1_gram1_right_eq box21891_1_gram2_checked box21891_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
