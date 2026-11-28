module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10530Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10530 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10530_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10530Pattern row10530Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box10530_10_start : Option (Grid 12) := box10530_10_startRows.map Grid.ofRows
private theorem box10530_10_start_eq : (some (angleStart row10530Pattern row10530Cuts (209329421742506, 209698857649439))) = box10530_10_start := by decide +kernel

private def box10530_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_start.bind (run row10530Orientation.signs 2 0x92a69063))).map Grid.toRows)
private def box10530_10_gram0_run0 : Option (Grid 12) := box10530_10_gram0_run0Rows.map Grid.ofRows
private theorem box10530_10_gram0_run0_eq : (box10530_10_start.bind (run row10530Orientation.signs 2 0x92a69063)) = box10530_10_gram0_run0 := by decide +kernel

private theorem box10530_10_gram0_run : box10530_10_start.bind (run row10530Orientation.signs 2 0x92a69063) = box10530_10_gram0_run0 :=
  box10530_10_gram0_run0_eq

private def box10530_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram0_run0 0 0 3 9 (-119787614801521) false).map Grid.toRows)
private def box10530_10_gram0_left : Option (Grid 12) := box10530_10_gram0_leftRows.map Grid.ofRows
private theorem box10530_10_gram0_left_eq : splitChild? row10530Orientation.signs box10530_10_gram0_run0 0 0 3 9 (-119787614801521) false = box10530_10_gram0_left := by decide +kernel

private def box10530_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram0_run0 0 0 3 9 (-119787614801521) true).map Grid.toRows)
private def box10530_10_gram0_right : Option (Grid 12) := box10530_10_gram0_rightRows.map Grid.ofRows
private theorem box10530_10_gram0_right_eq : splitChild? row10530Orientation.signs box10530_10_gram0_run0 0 0 3 9 (-119787614801521) true = box10530_10_gram0_right := by decide +kernel

private def box10530_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram0_left.bind (run row10530Orientation.signs 1 0x6397))).map Grid.toRows)
private def box10530_10_gram1_run0 : Option (Grid 12) := box10530_10_gram1_run0Rows.map Grid.ofRows
private theorem box10530_10_gram1_run0_eq : (box10530_10_gram0_left.bind (run row10530Orientation.signs 1 0x6397)) = box10530_10_gram1_run0 := by decide +kernel

private theorem box10530_10_gram1_run : box10530_10_gram0_left.bind (run row10530Orientation.signs 1 0x6397) = box10530_10_gram1_run0 :=
  box10530_10_gram1_run0_eq

def box10530_10_gram1 : Tree 12 := .close 1 0x6397
private theorem box10530_10_gram1_checked : box10530_10_gram1.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box10530_10_gram1_run (by decide +kernel)

private def box10530_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram0_right.bind (run row10530Orientation.signs 13 0x4031438043104031438043104031438043104031438043104031))).map Grid.toRows)
private def box10530_10_gram2_run0 : Option (Grid 12) := box10530_10_gram2_run0Rows.map Grid.ofRows
private theorem box10530_10_gram2_run0_eq : (box10530_10_gram0_right.bind (run row10530Orientation.signs 13 0x4031438043104031438043104031438043104031438043104031)) = box10530_10_gram2_run0 := by decide +kernel

private theorem box10530_10_gram2_run : box10530_10_gram0_right.bind (run row10530Orientation.signs 13 0x4031438043104031438043104031438043104031438043104031) = box10530_10_gram2_run0 :=
  box10530_10_gram2_run0_eq

private def box10530_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram2_run0 0 0 3 4 (101006904872563) false).map Grid.toRows)
private def box10530_10_gram2_left : Option (Grid 12) := box10530_10_gram2_leftRows.map Grid.ofRows
private theorem box10530_10_gram2_left_eq : splitChild? row10530Orientation.signs box10530_10_gram2_run0 0 0 3 4 (101006904872563) false = box10530_10_gram2_left := by decide +kernel

private def box10530_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram2_run0 0 0 3 4 (101006904872563) true).map Grid.toRows)
private def box10530_10_gram2_right : Option (Grid 12) := box10530_10_gram2_rightRows.map Grid.ofRows
private theorem box10530_10_gram2_right_eq : splitChild? row10530Orientation.signs box10530_10_gram2_run0 0 0 3 4 (101006904872563) true = box10530_10_gram2_right := by decide +kernel

private def box10530_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram2_left.bind (run row10530Orientation.signs 3 0x438081434031))).map Grid.toRows)
private def box10530_10_gram3_run0 : Option (Grid 12) := box10530_10_gram3_run0Rows.map Grid.ofRows
private theorem box10530_10_gram3_run0_eq : (box10530_10_gram2_left.bind (run row10530Orientation.signs 3 0x438081434031)) = box10530_10_gram3_run0 := by decide +kernel

private theorem box10530_10_gram3_run : box10530_10_gram2_left.bind (run row10530Orientation.signs 3 0x438081434031) = box10530_10_gram3_run0 :=
  box10530_10_gram3_run0_eq

private def box10530_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram3_run0 0 0 3 9 (-74831993377562) false).map Grid.toRows)
private def box10530_10_gram3_left : Option (Grid 12) := box10530_10_gram3_leftRows.map Grid.ofRows
private theorem box10530_10_gram3_left_eq : splitChild? row10530Orientation.signs box10530_10_gram3_run0 0 0 3 9 (-74831993377562) false = box10530_10_gram3_left := by decide +kernel

private def box10530_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram3_run0 0 0 3 9 (-74831993377562) true).map Grid.toRows)
private def box10530_10_gram3_right : Option (Grid 12) := box10530_10_gram3_rightRows.map Grid.ofRows
private theorem box10530_10_gram3_right_eq : splitChild? row10530Orientation.signs box10530_10_gram3_run0 0 0 3 9 (-74831993377562) true = box10530_10_gram3_right := by decide +kernel

private def box10530_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram3_left.bind (run row10530Orientation.signs 12 0x603232602130603276913260639761847693649361939263))).map Grid.toRows)
private def box10530_10_gram4_run0 : Option (Grid 12) := box10530_10_gram4_run0Rows.map Grid.ofRows
private theorem box10530_10_gram4_run0_eq : (box10530_10_gram3_left.bind (run row10530Orientation.signs 12 0x603232602130603276913260639761847693649361939263)) = box10530_10_gram4_run0 := by decide +kernel

private theorem box10530_10_gram4_run : box10530_10_gram3_left.bind (run row10530Orientation.signs 12 0x603232602130603276913260639761847693649361939263) = box10530_10_gram4_run0 :=
  box10530_10_gram4_run0_eq

private def box10530_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram4_run0 0 0 3 4 (77154861407511) false).map Grid.toRows)
private def box10530_10_gram4_left : Option (Grid 12) := box10530_10_gram4_leftRows.map Grid.ofRows
private theorem box10530_10_gram4_left_eq : splitChild? row10530Orientation.signs box10530_10_gram4_run0 0 0 3 4 (77154861407511) false = box10530_10_gram4_left := by decide +kernel

private def box10530_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram4_run0 0 0 3 4 (77154861407511) true).map Grid.toRows)
private def box10530_10_gram4_right : Option (Grid 12) := box10530_10_gram4_rightRows.map Grid.ofRows
private theorem box10530_10_gram4_right_eq : splitChild? row10530Orientation.signs box10530_10_gram4_run0 0 0 3 4 (77154861407511) true = box10530_10_gram4_right := by decide +kernel

private def box10530_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram4_left.bind (run row10530Orientation.signs 7 0x6074648340836073764370434031))).map Grid.toRows)
private def box10530_10_gram5_run0 : Option (Grid 12) := box10530_10_gram5_run0Rows.map Grid.ofRows
private theorem box10530_10_gram5_run0_eq : (box10530_10_gram4_left.bind (run row10530Orientation.signs 7 0x6074648340836073764370434031)) = box10530_10_gram5_run0 := by decide +kernel

private theorem box10530_10_gram5_run : box10530_10_gram4_left.bind (run row10530Orientation.signs 7 0x6074648340836073764370434031) = box10530_10_gram5_run0 :=
  box10530_10_gram5_run0_eq

def box10530_10_gram5 : Tree 12 := .close 7 0x6074648340836073764370434031
private theorem box10530_10_gram5_checked : box10530_10_gram5.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10530_10_gram5_run (by decide +kernel)

private def box10530_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram4_right.bind (run row10530Orientation.signs 32 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210b07460747063874360327691a0416470617087403240213042966174607470636032769164706170324042104296618460746493b07370638043704360434031))).map Grid.toRows)
private def box10530_10_gram6_run0 : Option (Grid 12) := box10530_10_gram6_run0Rows.map Grid.ofRows
private theorem box10530_10_gram6_run0_eq : (box10530_10_gram4_right.bind (run row10530Orientation.signs 32 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210b07460747063874360327691a0416470617087403240213042966174607470636032769164706170324042104296618460746493b07370638043704360434031)) = box10530_10_gram6_run0 := by decide +kernel

private def box10530_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram6_run0.bind (run row10530Orientation.signs 32 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210))).map Grid.toRows)
private def box10530_10_gram6_run32 : Option (Grid 12) := box10530_10_gram6_run32Rows.map Grid.ofRows
private theorem box10530_10_gram6_run32_eq : (box10530_10_gram6_run0.bind (run row10530Orientation.signs 32 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210)) = box10530_10_gram6_run32 := by decide +kernel

private def box10530_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram6_run32.bind (run row10530Orientation.signs 32 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b0424231647074607640))).map Grid.toRows)
private def box10530_10_gram6_run64 : Option (Grid 12) := box10530_10_gram6_run64Rows.map Grid.ofRows
private theorem box10530_10_gram6_run64_eq : (box10530_10_gram6_run32.bind (run row10530Orientation.signs 32 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b0424231647074607640)) = box10530_10_gram6_run64 := by decide +kernel

private def box10530_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram6_run64.bind (run row10530Orientation.signs 8 0x82b787a672a68276a2b5b2a5a794a694))).map Grid.toRows)
private def box10530_10_gram6_run96 : Option (Grid 12) := box10530_10_gram6_run96Rows.map Grid.ofRows
private theorem box10530_10_gram6_run96_eq : (box10530_10_gram6_run64.bind (run row10530Orientation.signs 8 0x82b787a672a68276a2b5b2a5a794a694)) = box10530_10_gram6_run96 := by decide +kernel

private theorem box10530_10_gram6_run : box10530_10_gram4_right.bind (run row10530Orientation.signs 104 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210b07460747063874360327691a0416470617087403240213042966174607470636032769164706170324042104296618460746493b07370638043704360434031) = box10530_10_gram6_run96 :=
  run_from_eq row10530Orientation.signs 32 72 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210b07460747063874360327691a0416470617087403240213042966174607470636032769164706170324042104296618460746493b07370638043704360434031 box10530_10_gram6_run0_eq (run_from_eq row10530Orientation.signs 32 40 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210 box10530_10_gram6_run32_eq (run_from_eq row10530Orientation.signs 32 8 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b0424231647074607640 box10530_10_gram6_run64_eq (box10530_10_gram6_run96_eq)))

def box10530_10_gram6 : Tree 12 := .close 104 0x82b787a672a68276a2b5b2a5a794a69464737463a26387437643ba40b2408240724032406497a097a796a37643764276a076a794a69490849874637460747463726370637643b042423164707460764072402130632098a6a79642766074726370636032647074607640b24032406320427660746032427072403240a397427672637063423164707640324021304210b07460747063874360327691a0416470617087403240213042966174607470636032769164706170324042104296618460746493b07370638043704360434031
private theorem box10530_10_gram6_checked : box10530_10_gram6.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box10530_10_gram6_run (by decide +kernel)

def box10530_10_gram4 : Tree 12 := .split 12 0x603232602130603276913260639761847693649361939263 3 4 (77154861407511) box10530_10_gram5 box10530_10_gram6
private theorem box10530_10_gram4_checked : box10530_10_gram4.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10530_10_gram4_run box10530_10_gram4_left_eq box10530_10_gram4_right_eq box10530_10_gram5_checked box10530_10_gram6_checked

private def box10530_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram3_right.bind (run row10530Orientation.signs 2 0x70939031))).map Grid.toRows)
private def box10530_10_gram7_run0 : Option (Grid 12) := box10530_10_gram7_run0Rows.map Grid.ofRows
private theorem box10530_10_gram7_run0_eq : (box10530_10_gram3_right.bind (run row10530Orientation.signs 2 0x70939031)) = box10530_10_gram7_run0 := by decide +kernel

private theorem box10530_10_gram7_run : box10530_10_gram3_right.bind (run row10530Orientation.signs 2 0x70939031) = box10530_10_gram7_run0 :=
  box10530_10_gram7_run0_eq

private def box10530_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram7_run0 0 0 3 4 (77154861407511) false).map Grid.toRows)
private def box10530_10_gram7_left : Option (Grid 12) := box10530_10_gram7_leftRows.map Grid.ofRows
private theorem box10530_10_gram7_left_eq : splitChild? row10530Orientation.signs box10530_10_gram7_run0 0 0 3 4 (77154861407511) false = box10530_10_gram7_left := by decide +kernel

private def box10530_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10530Orientation.signs box10530_10_gram7_run0 0 0 3 4 (77154861407511) true).map Grid.toRows)
private def box10530_10_gram7_right : Option (Grid 12) := box10530_10_gram7_rightRows.map Grid.ofRows
private theorem box10530_10_gram7_right_eq : splitChild? row10530Orientation.signs box10530_10_gram7_run0 0 0 3 4 (77154861407511) true = box10530_10_gram7_right := by decide +kernel

private def box10530_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram7_left.bind (run row10530Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10530_10_gram8_run0 : Option (Grid 12) := box10530_10_gram8_run0Rows.map Grid.ofRows
private theorem box10530_10_gram8_run0_eq : (box10530_10_gram7_left.bind (run row10530Orientation.signs 1 0x7043)) = box10530_10_gram8_run0 := by decide +kernel

private theorem box10530_10_gram8_run : box10530_10_gram7_left.bind (run row10530Orientation.signs 1 0x7043) = box10530_10_gram8_run0 :=
  box10530_10_gram8_run0_eq

def box10530_10_gram8 : Tree 12 := .close 1 0x7043
private theorem box10530_10_gram8_checked : box10530_10_gram8.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10530_10_gram8_run (by decide +kernel)

private def box10530_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram7_right.bind (run row10530Orientation.signs 7 0x9341439091309073904370434031))).map Grid.toRows)
private def box10530_10_gram9_run0 : Option (Grid 12) := box10530_10_gram9_run0Rows.map Grid.ofRows
private theorem box10530_10_gram9_run0_eq : (box10530_10_gram7_right.bind (run row10530Orientation.signs 7 0x9341439091309073904370434031)) = box10530_10_gram9_run0 := by decide +kernel

private theorem box10530_10_gram9_run : box10530_10_gram7_right.bind (run row10530Orientation.signs 7 0x9341439091309073904370434031) = box10530_10_gram9_run0 :=
  box10530_10_gram9_run0_eq

def box10530_10_gram9 : Tree 12 := .close 7 0x9341439091309073904370434031
private theorem box10530_10_gram9_checked : box10530_10_gram9.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box10530_10_gram9_run (by decide +kernel)

def box10530_10_gram7 : Tree 12 := .split 2 0x70939031 3 4 (77154861407511) box10530_10_gram8 box10530_10_gram9
private theorem box10530_10_gram7_checked : box10530_10_gram7.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10530_10_gram7_run box10530_10_gram7_left_eq box10530_10_gram7_right_eq box10530_10_gram8_checked box10530_10_gram9_checked

def box10530_10_gram3 : Tree 12 := .split 3 0x438081434031 3 9 (-74831993377562) box10530_10_gram4 box10530_10_gram7
private theorem box10530_10_gram3_checked : box10530_10_gram3.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box10530_10_gram3_run box10530_10_gram3_left_eq box10530_10_gram3_right_eq box10530_10_gram4_checked box10530_10_gram7_checked

private def box10530_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram2_right.bind (run row10530Orientation.signs 32 0x604260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106084804370436032403164703260431060848043704360327691403164706170326087407630431061846084814371438043704360324031326043106084804360324031326043106084649340314310))).map Grid.toRows)
private def box10530_10_gram10_run0 : Option (Grid 12) := box10530_10_gram10_run0Rows.map Grid.ofRows
private theorem box10530_10_gram10_run0_eq : (box10530_10_gram2_right.bind (run row10530Orientation.signs 32 0x604260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106084804370436032403164703260431060848043704360327691403164706170326087407630431061846084814371438043704360324031326043106084804360324031326043106084649340314310)) = box10530_10_gram10_run0 := by decide +kernel

private def box10530_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram10_run0.bind (run row10530Orientation.signs 32 0x6042603232614231426061302130632032104276217661846084718372638743764381438043603240316480647074603260764021306320431060848043704360324031647032604310))).map Grid.toRows)
private def box10530_10_gram10_run32 : Option (Grid 12) := box10530_10_gram10_run32Rows.map Grid.ofRows
private theorem box10530_10_gram10_run32_eq : (box10530_10_gram10_run0.bind (run row10530Orientation.signs 32 0x6042603232614231426061302130632032104276217661846084718372638743764381438043603240316480647074603260764021306320431060848043704360324031647032604310)) = box10530_10_gram10_run32 := by decide +kernel

private def box10530_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10530_10_gram10_run32.bind (run row10530Orientation.signs 5 0x60426032326142314260))).map Grid.toRows)
private def box10530_10_gram10_run64 : Option (Grid 12) := box10530_10_gram10_run64Rows.map Grid.ofRows
private theorem box10530_10_gram10_run64_eq : (box10530_10_gram10_run32.bind (run row10530Orientation.signs 5 0x60426032326142314260)) = box10530_10_gram10_run64 := by decide +kernel

private theorem box10530_10_gram10_run : box10530_10_gram2_right.bind (run row10530Orientation.signs 69 0x604260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106084804370436032403164703260431060848043704360327691403164706170326087407630431061846084814371438043704360324031326043106084804360324031326043106084649340314310) = box10530_10_gram10_run64 :=
  run_from_eq row10530Orientation.signs 32 37 0x604260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106084804370436032403164703260431060848043704360327691403164706170326087407630431061846084814371438043704360324031326043106084804360324031326043106084649340314310 box10530_10_gram10_run0_eq (run_from_eq row10530Orientation.signs 32 5 0x6042603232614231426061302130632032104276217661846084718372638743764381438043603240316480647074603260764021306320431060848043704360324031647032604310 box10530_10_gram10_run32_eq (box10530_10_gram10_run64_eq))

def box10530_10_gram10 : Tree 12 := .close 69 0x604260323261423142606130213063203210427621766184608471837263874376438143804360324031648064707460326076402130632043106084804370436032403164703260431060848043704360327691403164706170326087407630431061846084814371438043704360324031326043106084804360324031326043106084649340314310
private theorem box10530_10_gram10_checked : box10530_10_gram10.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box10530_10_gram10_run (by decide +kernel)

def box10530_10_gram2 : Tree 12 := .split 13 0x4031438043104031438043104031438043104031438043104031 3 4 (101006904872563) box10530_10_gram3 box10530_10_gram10
private theorem box10530_10_gram2_checked : box10530_10_gram2.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10530_10_gram2_run box10530_10_gram2_left_eq box10530_10_gram2_right_eq box10530_10_gram3_checked box10530_10_gram10_checked

def box10530_10_gram0 : Tree 12 := .split 2 0x92a69063 3 9 (-119787614801521) box10530_10_gram1 box10530_10_gram2
private theorem box10530_10_gram0_checked : box10530_10_gram0.checkToFrom row10530Orientation.signs (fun _ => false) box10530_10_start = true :=
  Tree.checkToFrom_split_eq box10530_10_gram0_run box10530_10_gram0_left_eq box10530_10_gram0_right_eq box10530_10_gram1_checked box10530_10_gram2_checked

def box10530_10 : CoherenceTree 12 := .box box10530_10_gram0

theorem box10530_10_checked : box10530_10.withAngles row10530Pattern row10530Orientation.signs row10530Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10530Pattern) (s := row10530Orientation.signs) (cuts := row10530Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box10530_10_gram0)
    box10530_10_start_eq box10530_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
