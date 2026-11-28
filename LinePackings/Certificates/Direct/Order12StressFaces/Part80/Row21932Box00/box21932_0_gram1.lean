module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box00.Bounds

/-! # Gram checks for row 21932 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram0_left.bind (run row21932Orientation.signs 13 0x7640705150212130321021533210215321303210215321303210))).map Grid.toRows)
private def box21932_0_gram1_run0 : Option (Grid 12) := box21932_0_gram1_run0Rows.map Grid.ofRows
private theorem box21932_0_gram1_run0_eq : (box21932_0_gram0_left.bind (run row21932Orientation.signs 13 0x7640705150212130321021533210215321303210215321303210)) = box21932_0_gram1_run0 := by decide +kernel

private theorem box21932_0_gram1_run : box21932_0_gram0_left.bind (run row21932Orientation.signs 13 0x7640705150212130321021533210215321303210215321303210) = box21932_0_gram1_run0 :=
  box21932_0_gram1_run0_eq

private def box21932_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram1_run0 0 0 2 4 (-148302230410707) false).map Grid.toRows)
private def box21932_0_gram1_left : Option (Grid 12) := box21932_0_gram1_leftRows.map Grid.ofRows
private theorem box21932_0_gram1_left_eq : splitChild? row21932Orientation.signs box21932_0_gram1_run0 0 0 2 4 (-148302230410707) false = box21932_0_gram1_left := by decide +kernel

private def box21932_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram1_run0 0 0 2 4 (-148302230410707) true).map Grid.toRows)
private def box21932_0_gram1_right : Option (Grid 12) := box21932_0_gram1_rightRows.map Grid.ofRows
private theorem box21932_0_gram1_right_eq : splitChild? row21932Orientation.signs box21932_0_gram1_run0 0 0 2 4 (-148302230410707) true = box21932_0_gram1_right := by decide +kernel

private def box21932_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram1_left.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732423140313210a2742153a24343a2a382a342a73282714351a3414231542053103210a176a274617421749764a743a24361727642504243514231432121405420))).map Grid.toRows)
private def box21932_0_gram2_run0 : Option (Grid 12) := box21932_0_gram2_run0Rows.map Grid.ofRows
private theorem box21932_0_gram2_run0_eq : (box21932_0_gram1_left.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732423140313210a2742153a24343a2a382a342a73282714351a3414231542053103210a176a274617421749764a743a24361727642504243514231432121405420)) = box21932_0_gram2_run0 := by decide +kernel

private def box21932_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram2_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732))).map Grid.toRows)
private def box21932_0_gram2_run32 : Option (Grid 12) := box21932_0_gram2_run32Rows.map Grid.ofRows
private theorem box21932_0_gram2_run32_eq : (box21932_0_gram2_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732)) = box21932_0_gram2_run32 := by decide +kernel

private def box21932_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram2_run32.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a940954054205310))).map Grid.toRows)
private def box21932_0_gram2_run64 : Option (Grid 12) := box21932_0_gram2_run64Rows.map Grid.ofRows
private theorem box21932_0_gram2_run64_eq : (box21932_0_gram2_run32.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a940954054205310)) = box21932_0_gram2_run64 := by decide +kernel

private def box21932_0_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram2_run64.bind (run row21932Orientation.signs 3 0x95baa5b9a9b5))).map Grid.toRows)
private def box21932_0_gram2_run96 : Option (Grid 12) := box21932_0_gram2_run96Rows.map Grid.ofRows
private theorem box21932_0_gram2_run96_eq : (box21932_0_gram2_run64.bind (run row21932Orientation.signs 3 0x95baa5b9a9b5)) = box21932_0_gram2_run96 := by decide +kernel

private theorem box21932_0_gram2_run : box21932_0_gram1_left.bind (run row21932Orientation.signs 99 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732423140313210a2742153a24343a2a382a342a73282714351a3414231542053103210a176a274617421749764a743a24361727642504243514231432121405420) = box21932_0_gram2_run96 :=
  run_from_eq row21932Orientation.signs 32 67 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732423140313210a2742153a24343a2a382a342a73282714351a3414231542053103210a176a274617421749764a743a24361727642504243514231432121405420 box21932_0_gram2_run0_eq (run_from_eq row21932Orientation.signs 32 35 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732 box21932_0_gram2_run32_eq (run_from_eq row21932Orientation.signs 32 3 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a940954054205310 box21932_0_gram2_run64_eq (box21932_0_gram2_run96_eq)))

def box21932_0_gram2 : Tree 12 := .close 99 0x95baa5b9a9b5a532a341a94095405420321095baa5b9a9b5a27421642153a243a04343a2a142a0425042a53295714351a341534154314231403197609460a9409540542053103210a27461742174716470642153a24343a261727642a142a0425042a03243517051543142314031946054203210a274217471642153a24343a261727642a732423140313210a2742153a24343a2a382a342a73282714351a3414231542053103210a176a274617421749764a743a24361727642504243514231432121405420
private theorem box21932_0_gram2_checked : box21932_0_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram2_run (by decide +kernel)

private theorem box21932_0_gram3_run : box21932_0_gram1_right.bind (run row21932Orientation.signs 0 0x0) = box21932_0_gram1_right :=
  run_from_zero row21932Orientation.signs 0 box21932_0_gram1_right

private def box21932_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram1_right 0 0 1 2 (76634095005883) false).map Grid.toRows)
private def box21932_0_gram3_left : Option (Grid 12) := box21932_0_gram3_leftRows.map Grid.ofRows
private theorem box21932_0_gram3_left_eq : splitChild? row21932Orientation.signs box21932_0_gram1_right 0 0 1 2 (76634095005883) false = box21932_0_gram3_left := by decide +kernel

private def box21932_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram1_right 0 0 1 2 (76634095005883) true).map Grid.toRows)
private def box21932_0_gram3_right : Option (Grid 12) := box21932_0_gram3_rightRows.map Grid.ofRows
private theorem box21932_0_gram3_right_eq : splitChild? row21932Orientation.signs box21932_0_gram1_right 0 0 1 2 (76634095005883) true = box21932_0_gram3_right := by decide +kernel

private def box21932_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram3_left.bind (run row21932Orientation.signs 16 0x2153a74382714351542173215321702132102153321021537051532150213210))).map Grid.toRows)
private def box21932_0_gram4_run0 : Option (Grid 12) := box21932_0_gram4_run0Rows.map Grid.ofRows
private theorem box21932_0_gram4_run0_eq : (box21932_0_gram3_left.bind (run row21932Orientation.signs 16 0x2153a74382714351542173215321702132102153321021537051532150213210)) = box21932_0_gram4_run0 := by decide +kernel

private theorem box21932_0_gram4_run : box21932_0_gram3_left.bind (run row21932Orientation.signs 16 0x2153a74382714351542173215321702132102153321021537051532150213210) = box21932_0_gram4_run0 :=
  box21932_0_gram4_run0_eq

private def box21932_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram4_run0 0 0 2 4 (-126321671573356) false).map Grid.toRows)
private def box21932_0_gram4_left : Option (Grid 12) := box21932_0_gram4_leftRows.map Grid.ofRows
private theorem box21932_0_gram4_left_eq : splitChild? row21932Orientation.signs box21932_0_gram4_run0 0 0 2 4 (-126321671573356) false = box21932_0_gram4_left := by decide +kernel

private def box21932_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram4_run0 0 0 2 4 (-126321671573356) true).map Grid.toRows)
private def box21932_0_gram4_right : Option (Grid 12) := box21932_0_gram4_rightRows.map Grid.ofRows
private theorem box21932_0_gram4_right_eq : splitChild? row21932Orientation.signs box21932_0_gram4_run0 0 0 2 4 (-126321671573356) true = box21932_0_gram4_right := by decide +kernel

private def box21932_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram4_left.bind (run row21932Orientation.signs 17 0x9540a274a761946043a26072a142a042a2746174a7649764706461727642a2415421))).map Grid.toRows)
private def box21932_0_gram5_run0 : Option (Grid 12) := box21932_0_gram5_run0Rows.map Grid.ofRows
private theorem box21932_0_gram5_run0_eq : (box21932_0_gram4_left.bind (run row21932Orientation.signs 17 0x9540a274a761946043a26072a142a042a2746174a7649764706461727642a2415421)) = box21932_0_gram5_run0 := by decide +kernel

private theorem box21932_0_gram5_run : box21932_0_gram4_left.bind (run row21932Orientation.signs 17 0x9540a274a761946043a26072a142a042a2746174a7649764706461727642a2415421) = box21932_0_gram5_run0 :=
  box21932_0_gram5_run0_eq

private def box21932_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram5_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21932_0_gram5_left : Option (Grid 12) := box21932_0_gram5_leftRows.map Grid.ofRows
private theorem box21932_0_gram5_left_eq : splitChild? row21932Orientation.signs box21932_0_gram5_run0 0 0 1 2 (60820908172956) false = box21932_0_gram5_left := by decide +kernel

private def box21932_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram5_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21932_0_gram5_right : Option (Grid 12) := box21932_0_gram5_rightRows.map Grid.ofRows
private theorem box21932_0_gram5_right_eq : splitChild? row21932Orientation.signs box21932_0_gram5_run0 0 0 1 2 (60820908172956) true = box21932_0_gram5_right := by decide +kernel

private def box21932_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram5_left.bind (run row21932Orientation.signs 32 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a132813280327032978198718271732153215021a96097609460215095103210a274978398532153a743a243914343726072a34285328132a0327032827143513251a2415421732153215021))).map Grid.toRows)
private def box21932_0_gram6_run0 : Option (Grid 12) := box21932_0_gram6_run0Rows.map Grid.ofRows
private theorem box21932_0_gram6_run0_eq : (box21932_0_gram5_left.bind (run row21932Orientation.signs 32 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a132813280327032978198718271732153215021a96097609460215095103210a274978398532153a743a243914343726072a34285328132a0327032827143513251a2415421732153215021)) = box21932_0_gram6_run0 := by decide +kernel

private def box21932_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram6_run0.bind (run row21932Orientation.signs 31 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a13281328032703297819871))).map Grid.toRows)
private def box21932_0_gram6_run32 : Option (Grid 12) := box21932_0_gram6_run32Rows.map Grid.ofRows
private theorem box21932_0_gram6_run32_eq : (box21932_0_gram6_run0.bind (run row21932Orientation.signs 31 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a13281328032703297819871)) = box21932_0_gram6_run32 := by decide +kernel

private theorem box21932_0_gram6_run : box21932_0_gram5_left.bind (run row21932Orientation.signs 63 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a132813280327032978198718271732153215021a96097609460215095103210a274978398532153a743a243914343726072a34285328132a0327032827143513251a2415421732153215021) = box21932_0_gram6_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a132813280327032978198718271732153215021a96097609460215095103210a274978398532153a743a243914343726072a34285328132a0327032827143513251a2415421732153215021 box21932_0_gram6_run0_eq (box21932_0_gram6_run32_eq)

def box21932_0_gram6 : Tree 12 := .close 63 0x97537532978198717321976021505310321095baa5b9a587a9b571a4908395738053914343726072a142a732a53285327532a132813280327032978198718271732153215021a96097609460215095103210a274978398532153a743a243914343726072a34285328132a0327032827143513251a2415421732153215021
private theorem box21932_0_gram6_checked : box21932_0_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram6_run (by decide +kernel)

private def box21932_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a26372a732a532a341954095baa5b9a9b5a142a53295714031a960976094609540a2747164a24343a261726072a342a732a032a341a241403154217321432170213210))).map Grid.toRows)
private def box21932_0_gram7_run0 : Option (Grid 12) := box21932_0_gram7_run0Rows.map Grid.ofRows
private theorem box21932_0_gram7_run0_eq : (box21932_0_gram5_right.bind (run row21932Orientation.signs 32 0xa396a9b5a67463a26372a732a532a341954095baa5b9a9b5a142a53295714031a960976094609540a2747164a24343a261726072a342a732a032a341a241403154217321432170213210)) = box21932_0_gram7_run0 := by decide +kernel

private def box21932_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram7_run0.bind (run row21932Orientation.signs 5 0xa396a9b5a67463a26372))).map Grid.toRows)
private def box21932_0_gram7_run32 : Option (Grid 12) := box21932_0_gram7_run32Rows.map Grid.ofRows
private theorem box21932_0_gram7_run32_eq : (box21932_0_gram7_run0.bind (run row21932Orientation.signs 5 0xa396a9b5a67463a26372)) = box21932_0_gram7_run32 := by decide +kernel

private theorem box21932_0_gram7_run : box21932_0_gram5_right.bind (run row21932Orientation.signs 37 0xa396a9b5a67463a26372a732a532a341954095baa5b9a9b5a142a53295714031a960976094609540a2747164a24343a261726072a342a732a032a341a241403154217321432170213210) = box21932_0_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0xa396a9b5a67463a26372a732a532a341954095baa5b9a9b5a142a53295714031a960976094609540a2747164a24343a261726072a342a732a032a341a241403154217321432170213210 box21932_0_gram7_run0_eq (box21932_0_gram7_run32_eq)

def box21932_0_gram7 : Tree 12 := .close 37 0xa396a9b5a67463a26372a732a532a341954095baa5b9a9b5a142a53295714031a960976094609540a2747164a24343a261726072a342a732a032a341a241403154217321432170213210
private theorem box21932_0_gram7_checked : box21932_0_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram7_run (by decide +kernel)

def box21932_0_gram5 : Tree 12 := .split 17 0x9540a274a761946043a26072a142a042a2746174a7649764706461727642a2415421 1 2 (60820908172956) box21932_0_gram6 box21932_0_gram7
private theorem box21932_0_gram5_checked : box21932_0_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram5_run box21932_0_gram5_left_eq box21932_0_gram5_right_eq box21932_0_gram6_checked box21932_0_gram7_checked

private def box21932_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram4_right.bind (run row21932Orientation.signs 11 0xa04286719460a2749764706486724372617260727642))).map Grid.toRows)
private def box21932_0_gram8_run0 : Option (Grid 12) := box21932_0_gram8_run0Rows.map Grid.ofRows
private theorem box21932_0_gram8_run0_eq : (box21932_0_gram4_right.bind (run row21932Orientation.signs 11 0xa04286719460a2749764706486724372617260727642)) = box21932_0_gram8_run0 := by decide +kernel

private theorem box21932_0_gram8_run : box21932_0_gram4_right.bind (run row21932Orientation.signs 11 0xa04286719460a2749764706486724372617260727642) = box21932_0_gram8_run0 :=
  box21932_0_gram8_run0_eq

private def box21932_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram8_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21932_0_gram8_left : Option (Grid 12) := box21932_0_gram8_leftRows.map Grid.ofRows
private theorem box21932_0_gram8_left_eq : splitChild? row21932Orientation.signs box21932_0_gram8_run0 0 0 1 2 (60820908172956) false = box21932_0_gram8_left := by decide +kernel

private def box21932_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram8_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21932_0_gram8_right : Option (Grid 12) := box21932_0_gram8_rightRows.map Grid.ofRows
private theorem box21932_0_gram8_right_eq : splitChild? row21932Orientation.signs box21932_0_gram8_run0 0 0 1 2 (60820908172956) true = box21932_0_gram8_right := by decide +kernel

private def box21932_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram8_left.bind (run row21932Orientation.signs 32 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460215095103210a08671648693985321539543a2439143904363726172607271428532543281328032703282714351325140515431542173215321432150213210))).map Grid.toRows)
private def box21932_0_gram9_run0 : Option (Grid 12) := box21932_0_gram9_run0Rows.map Grid.ofRows
private theorem box21932_0_gram9_run0_eq : (box21932_0_gram8_left.bind (run row21932Orientation.signs 32 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460215095103210a08671648693985321539543a2439143904363726172607271428532543281328032703282714351325140515431542173215321432150213210)) = box21932_0_gram9_run0 := by decide +kernel

private def box21932_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram9_run0.bind (run row21932Orientation.signs 32 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460))).map Grid.toRows)
private def box21932_0_gram9_run32 : Option (Grid 12) := box21932_0_gram9_run32Rows.map Grid.ofRows
private theorem box21932_0_gram9_run32_eq : (box21932_0_gram9_run0.bind (run row21932Orientation.signs 32 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460)) = box21932_0_gram9_run32 := by decide +kernel

private def box21932_0_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram9_run32.bind (run row21932Orientation.signs 6 0x926494539253954343515421))).map Grid.toRows)
private def box21932_0_gram9_run64 : Option (Grid 12) := box21932_0_gram9_run64Rows.map Grid.ofRows
private theorem box21932_0_gram9_run64_eq : (box21932_0_gram9_run32.bind (run row21932Orientation.signs 6 0x926494539253954343515421)) = box21932_0_gram9_run64 := by decide +kernel

private theorem box21932_0_gram9_run : box21932_0_gram8_left.bind (run row21932Orientation.signs 70 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460215095103210a08671648693985321539543a2439143904363726172607271428532543281328032703282714351325140515431542173215321432150213210) = box21932_0_gram9_run64 :=
  run_from_eq row21932Orientation.signs 32 38 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460215095103210a08671648693985321539543a2439143904363726172607271428532543281328032703282714351325140515431542173215321432150213210 box21932_0_gram9_run0_eq (run_from_eq row21932Orientation.signs 32 6 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460 box21932_0_gram9_run32_eq (box21932_0_gram9_run64_eq))

def box21932_0_gram9 : Tree 12 := .close 70 0x926494539253954343515421432194602150531095baa5b9a587a9b5a57492839083a5738053a7439543a382a342853275329871827143514051543154217321532143215021a96097609460215095103210a08671648693985321539543a2439143904363726172607271428532543281328032703282714351325140515431542173215321432150213210
private theorem box21932_0_gram9_checked : box21932_0_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram9_run (by decide +kernel)

private def box21932_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram8_right.bind (run row21932Orientation.signs 6 0xa34273215321432170213210))).map Grid.toRows)
private def box21932_0_gram10_run0 : Option (Grid 12) := box21932_0_gram10_run0Rows.map Grid.ofRows
private theorem box21932_0_gram10_run0_eq : (box21932_0_gram8_right.bind (run row21932Orientation.signs 6 0xa34273215321432170213210)) = box21932_0_gram10_run0 := by decide +kernel

private theorem box21932_0_gram10_run : box21932_0_gram8_right.bind (run row21932Orientation.signs 6 0xa34273215321432170213210) = box21932_0_gram10_run0 :=
  box21932_0_gram10_run0_eq

private def box21932_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram10_run0 0 0 2 4 (-115331392154681) false).map Grid.toRows)
private def box21932_0_gram10_left : Option (Grid 12) := box21932_0_gram10_leftRows.map Grid.ofRows
private theorem box21932_0_gram10_left_eq : splitChild? row21932Orientation.signs box21932_0_gram10_run0 0 0 2 4 (-115331392154681) false = box21932_0_gram10_left := by decide +kernel

private def box21932_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram10_run0 0 0 2 4 (-115331392154681) true).map Grid.toRows)
private def box21932_0_gram10_right : Option (Grid 12) := box21932_0_gram10_rightRows.map Grid.ofRows
private theorem box21932_0_gram10_right_eq : splitChild? row21932Orientation.signs box21932_0_gram10_run0 0 0 2 4 (-115331392154681) true = box21932_0_gram10_right := by decide +kernel

private def box21932_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram10_left.bind (run row21932Orientation.signs 32 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a53275328032409197819871867195718271a76173216190a960976094609160a176a2747164706491636372617260727642a34271427042a732a032a24154214321))).map Grid.toRows)
private def box21932_0_gram11_run0 : Option (Grid 12) := box21932_0_gram11_run0Rows.map Grid.ofRows
private theorem box21932_0_gram11_run0_eq : (box21932_0_gram10_left.bind (run row21932Orientation.signs 32 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a53275328032409197819871867195718271a76173216190a960976094609160a176a2747164706491636372617260727642a34271427042a732a032a24154214321)) = box21932_0_gram11_run0 := by decide +kernel

private def box21932_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram11_run0.bind (run row21932Orientation.signs 32 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a532))).map Grid.toRows)
private def box21932_0_gram11_run32 : Option (Grid 12) := box21932_0_gram11_run32Rows.map Grid.ofRows
private theorem box21932_0_gram11_run32_eq : (box21932_0_gram11_run0.bind (run row21932Orientation.signs 32 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a532)) = box21932_0_gram11_run32 := by decide +kernel

private def box21932_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram11_run32.bind (run row21932Orientation.signs 2 0x945343a2))).map Grid.toRows)
private def box21932_0_gram11_run64 : Option (Grid 12) := box21932_0_gram11_run64Rows.map Grid.ofRows
private theorem box21932_0_gram11_run64_eq : (box21932_0_gram11_run32.bind (run row21932Orientation.signs 2 0x945343a2)) = box21932_0_gram11_run64 := by decide +kernel

private theorem box21932_0_gram11_run : box21932_0_gram10_left.bind (run row21932Orientation.signs 66 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a53275328032409197819871867195718271a76173216190a960976094609160a176a2747164706491636372617260727642a34271427042a732a032a24154214321) = box21932_0_gram11_run64 :=
  run_from_eq row21932Orientation.signs 32 34 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a53275328032409197819871867195718271a76173216190a960976094609160a176a2747164706491636372617260727642a34271427042a732a032a24154214321 box21932_0_gram11_run0_eq (run_from_eq row21932Orientation.signs 32 2 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a532 box21932_0_gram11_run32_eq (box21932_0_gram11_run64_eq))

def box21932_0_gram11 : Tree 12 := .close 66 0x945343a2a352a2515490946095baa5b9a9b5a2749573a142a532978198717321a960a76097609160a5b9a086a076a9b5a674a2747164869395736072a34261427042a53275328032409197819871867195718271a76173216190a960976094609160a176a2747164706491636372617260727642a34271427042a732a032a24154214321
private theorem box21932_0_gram11_checked : box21932_0_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram11_run (by decide +kernel)

private def box21932_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram10_right.bind (run row21932Orientation.signs 32 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172a53285327532813280329781987186719571827154217321a9609760a674a27471647064a743a2439143a043617260727642a342734261427042543243214021))).map Grid.toRows)
private def box21932_0_gram12_run0 : Option (Grid 12) := box21932_0_gram12_run0Rows.map Grid.ofRows
private theorem box21932_0_gram12_run0_eq : (box21932_0_gram10_right.bind (run row21932Orientation.signs 32 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172a53285327532813280329781987186719571827154217321a9609760a674a27471647064a743a2439143a043617260727642a342734261427042543243214021)) = box21932_0_gram12_run0 := by decide +kernel

private def box21932_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram12_run0.bind (run row21932Orientation.signs 28 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172))).map Grid.toRows)
private def box21932_0_gram12_run32 : Option (Grid 12) := box21932_0_gram12_run32Rows.map Grid.ofRows
private theorem box21932_0_gram12_run32_eq : (box21932_0_gram12_run0.bind (run row21932Orientation.signs 28 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172)) = box21932_0_gram12_run32 := by decide +kernel

private theorem box21932_0_gram12_run : box21932_0_gram10_right.bind (run row21932Orientation.signs 60 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172a53285327532813280329781987186719571827154217321a9609760a674a27471647064a743a2439143a043617260727642a342734261427042543243214021) = box21932_0_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 28 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172a53285327532813280329781987186719571827154217321a9609760a674a27471647064a743a2439143a043617260727642a342734261427042543243214021 box21932_0_gram12_run0_eq (box21932_0_gram12_run32_eq)

def box21932_0_gram12 : Tree 12 := .close 60 0xa9b5a974a7549573a7539762a532978194609260916095baa5b9a586a9b5a6746574a27471648693928390839573a743a382657263726172a53285327532813280329781987186719571827154217321a9609760a674a27471647064a743a2439143a043617260727642a342734261427042543243214021
private theorem box21932_0_gram12_checked : box21932_0_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram12_run (by decide +kernel)

def box21932_0_gram10 : Tree 12 := .split 6 0xa34273215321432170213210 2 4 (-115331392154681) box21932_0_gram11 box21932_0_gram12
private theorem box21932_0_gram10_checked : box21932_0_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram10_run box21932_0_gram10_left_eq box21932_0_gram10_right_eq box21932_0_gram11_checked box21932_0_gram12_checked

def box21932_0_gram8 : Tree 12 := .split 11 0xa04286719460a2749764706486724372617260727642 1 2 (60820908172956) box21932_0_gram9 box21932_0_gram10
private theorem box21932_0_gram8_checked : box21932_0_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram8_run box21932_0_gram8_left_eq box21932_0_gram8_right_eq box21932_0_gram9_checked box21932_0_gram10_checked

def box21932_0_gram4 : Tree 12 := .split 16 0x2153a74382714351542173215321702132102153321021537051532150213210 2 4 (-126321671573356) box21932_0_gram5 box21932_0_gram8
private theorem box21932_0_gram4_checked : box21932_0_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram4_run box21932_0_gram4_left_eq box21932_0_gram4_right_eq box21932_0_gram5_checked box21932_0_gram8_checked

private def box21932_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram3_right.bind (run row21932Orientation.signs 26 0x80328271a241823154217321532143217021502121303210a274a743753281328231732143212130321082717051502121303210))).map Grid.toRows)
private def box21932_0_gram13_run0 : Option (Grid 12) := box21932_0_gram13_run0Rows.map Grid.ofRows
private theorem box21932_0_gram13_run0_eq : (box21932_0_gram3_right.bind (run row21932Orientation.signs 26 0x80328271a241823154217321532143217021502121303210a274a743753281328231732143212130321082717051502121303210)) = box21932_0_gram13_run0 := by decide +kernel

private theorem box21932_0_gram13_run : box21932_0_gram3_right.bind (run row21932Orientation.signs 26 0x80328271a241823154217321532143217021502121303210a274a743753281328231732143212130321082717051502121303210) = box21932_0_gram13_run0 :=
  box21932_0_gram13_run0_eq

private def box21932_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram13_run0 0 0 2 4 (-126321671573356) false).map Grid.toRows)
private def box21932_0_gram13_left : Option (Grid 12) := box21932_0_gram13_leftRows.map Grid.ofRows
private theorem box21932_0_gram13_left_eq : splitChild? row21932Orientation.signs box21932_0_gram13_run0 0 0 2 4 (-126321671573356) false = box21932_0_gram13_left := by decide +kernel

private def box21932_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_0_gram13_run0 0 0 2 4 (-126321671573356) true).map Grid.toRows)
private def box21932_0_gram13_right : Option (Grid 12) := box21932_0_gram13_rightRows.map Grid.ofRows
private theorem box21932_0_gram13_right_eq : splitChild? row21932Orientation.signs box21932_0_gram13_run0 0 0 2 4 (-126321671573356) true = box21932_0_gram13_right := by decide +kernel

private def box21932_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram13_left.bind (run row21932Orientation.signs 27 0xa9b59573a9627342a5329781987195719761a34142319721921071a4a674a274a743a243914343a2617297627642a142a132a2414321))).map Grid.toRows)
private def box21932_0_gram14_run0 : Option (Grid 12) := box21932_0_gram14_run0Rows.map Grid.ofRows
private theorem box21932_0_gram14_run0_eq : (box21932_0_gram13_left.bind (run row21932Orientation.signs 27 0xa9b59573a9627342a5329781987195719761a34142319721921071a4a674a274a743a243914343a2617297627642a142a132a2414321)) = box21932_0_gram14_run0 := by decide +kernel

private theorem box21932_0_gram14_run : box21932_0_gram13_left.bind (run row21932Orientation.signs 27 0xa9b59573a9627342a5329781987195719761a34142319721921071a4a674a274a743a243914343a2617297627642a142a132a2414321) = box21932_0_gram14_run0 :=
  box21932_0_gram14_run0_eq

def box21932_0_gram14 : Tree 12 := .close 27 0xa9b59573a9627342a5329781987195719761a34142319721921071a4a674a274a743a243914343a2617297627642a142a132a2414321
private theorem box21932_0_gram14_checked : box21932_0_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box21932_0_gram14_run (by decide +kernel)

private def box21932_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram13_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190976094609210869391736072983197219210706491736072a532972197609210706491436072a342a14240319460a27497647064867263724372617260727642))).map Grid.toRows)
private def box21932_0_gram15_run0 : Option (Grid 12) := box21932_0_gram15_run0Rows.map Grid.ofRows
private theorem box21932_0_gram15_run0_eq : (box21932_0_gram13_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190976094609210869391736072983197219210706491736072a532972197609210706491436072a342a14240319460a27497647064867263724372617260727642)) = box21932_0_gram15_run0 := by decide +kernel

private def box21932_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_0_gram15_run0.bind (run row21932Orientation.signs 31 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190))).map Grid.toRows)
private def box21932_0_gram15_run32 : Option (Grid 12) := box21932_0_gram15_run32Rows.map Grid.ofRows
private theorem box21932_0_gram15_run32_eq : (box21932_0_gram15_run0.bind (run row21932Orientation.signs 31 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190)) = box21932_0_gram15_run32 := by decide +kernel

private theorem box21932_0_gram15_run : box21932_0_gram13_right.bind (run row21932Orientation.signs 63 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190976094609210869391736072983197219210706491736072a532972197609210706491436072a342a14240319460a27497647064867263724372617260727642) = box21932_0_gram15_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190976094609210869391736072983197219210706491736072a532972197609210706491436072a342a14240319460a27497647064867263724372617260727642 box21932_0_gram15_run0_eq (box21932_0_gram15_run32_eq)

def box21932_0_gram15 : Tree 12 := .close 63 0xa096a9b5a674a753a342a532a05195baa5b9a9b5a274a753a253a96095baa5b9a086a9b58693a96098609540a08686939871867195719861983197216190976094609210869391736072983197219210706491736072a532972197609210706491436072a342a14240319460a27497647064867263724372617260727642
private theorem box21932_0_gram15_checked : box21932_0_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box21932_0_gram15_run (by decide +kernel)

def box21932_0_gram13 : Tree 12 := .split 26 0x80328271a241823154217321532143217021502121303210a274a743753281328231732143212130321082717051502121303210 2 4 (-126321671573356) box21932_0_gram14 box21932_0_gram15
private theorem box21932_0_gram13_checked : box21932_0_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram13_run box21932_0_gram13_left_eq box21932_0_gram13_right_eq box21932_0_gram14_checked box21932_0_gram15_checked

def box21932_0_gram3 : Tree 12 := .split 0 0x0 1 2 (76634095005883) box21932_0_gram4 box21932_0_gram13
private theorem box21932_0_gram3_checked : box21932_0_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_0_gram3_run box21932_0_gram3_left_eq box21932_0_gram3_right_eq box21932_0_gram4_checked box21932_0_gram13_checked

def box21932_0_gram1 : Tree 12 := .split 13 0x7640705150212130321021533210215321303210215321303210 2 4 (-148302230410707) box21932_0_gram2 box21932_0_gram3
theorem box21932_0_gram1_checked : box21932_0_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_0_gram1_run box21932_0_gram1_left_eq box21932_0_gram1_right_eq box21932_0_gram2_checked box21932_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
