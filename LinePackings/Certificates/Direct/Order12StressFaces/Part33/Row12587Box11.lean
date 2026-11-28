module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12587_11_start : Option (Grid 12) := box12587_11_startRows.map Grid.ofRows
private theorem box12587_11_start_eq : (some (angleStart row12587Pattern row12587Cuts (207851678114774, 208221114021707))) = box12587_11_start := by decide +kernel

private def box12587_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_start.bind (run row12587Orientation.signs 17 0x403132404398984340313210439861a742a5a2655394a984b3849083984365a24381))).map Grid.toRows)
private def box12587_11_gram0_run0 : Option (Grid 12) := box12587_11_gram0_run0Rows.map Grid.ofRows
private theorem box12587_11_gram0_run0_eq : (box12587_11_start.bind (run row12587Orientation.signs 17 0x403132404398984340313210439861a742a5a2655394a984b3849083984365a24381)) = box12587_11_gram0_run0 := by decide +kernel

private theorem box12587_11_gram0_run : box12587_11_start.bind (run row12587Orientation.signs 17 0x403132404398984340313210439861a742a5a2655394a984b3849083984365a24381) = box12587_11_gram0_run0 :=
  box12587_11_gram0_run0_eq

private def box12587_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_11_gram0_run0 0 0 3 10 (-124670334257540) false).map Grid.toRows)
private def box12587_11_gram0_left : Option (Grid 12) := box12587_11_gram0_leftRows.map Grid.ofRows
private theorem box12587_11_gram0_left_eq : splitChild? row12587Orientation.signs box12587_11_gram0_run0 0 0 3 10 (-124670334257540) false = box12587_11_gram0_left := by decide +kernel

private def box12587_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_11_gram0_run0 0 0 3 10 (-124670334257540) true).map Grid.toRows)
private def box12587_11_gram0_right : Option (Grid 12) := box12587_11_gram0_rightRows.map Grid.ofRows
private theorem box12587_11_gram0_right_eq : splitChild? row12587Orientation.signs box12587_11_gram0_run0 0 0 3 10 (-124670334257540) true = box12587_11_gram0_right := by decide +kernel

private def box12587_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943))).map Grid.toRows)
private def box12587_11_gram1_run0 : Option (Grid 12) := box12587_11_gram1_run0Rows.map Grid.ofRows
private theorem box12587_11_gram1_run0_eq : (box12587_11_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943)) = box12587_11_gram1_run0 := by decide +kernel

private theorem box12587_11_gram1_run : box12587_11_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943) = box12587_11_gram1_run0 :=
  box12587_11_gram1_run0_eq

private def box12587_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_11_gram1_run0 0 0 3 10 (-166445724139624) false).map Grid.toRows)
private def box12587_11_gram1_left : Option (Grid 12) := box12587_11_gram1_leftRows.map Grid.ofRows
private theorem box12587_11_gram1_left_eq : splitChild? row12587Orientation.signs box12587_11_gram1_run0 0 0 3 10 (-166445724139624) false = box12587_11_gram1_left := by decide +kernel

private def box12587_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_11_gram1_run0 0 0 3 10 (-166445724139624) true).map Grid.toRows)
private def box12587_11_gram1_right : Option (Grid 12) := box12587_11_gram1_rightRows.map Grid.ofRows
private theorem box12587_11_gram1_right_eq : splitChild? row12587Orientation.signs box12587_11_gram1_run0 0 0 3 10 (-166445724139624) true = box12587_11_gram1_right := by decide +kernel

private def box12587_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram1_left.bind (run row12587Orientation.signs 32 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b9507361527081403132402130659742a5a26553a45394a1945194b384b49371839143814343a14031324096ba43a8ba98b49893a791a7659795a451a487a3a173a943))).map Grid.toRows)
private def box12587_11_gram2_run0 : Option (Grid 12) := box12587_11_gram2_run0Rows.map Grid.ofRows
private theorem box12587_11_gram2_run0_eq : (box12587_11_gram1_left.bind (run row12587Orientation.signs 32 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b9507361527081403132402130659742a5a26553a45394a1945194b384b49371839143814343a14031324096ba43a8ba98b49893a791a7659795a451a487a3a173a943)) = box12587_11_gram2_run0 := by decide +kernel

private def box12587_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram2_run0.bind (run row12587Orientation.signs 19 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b95073))).map Grid.toRows)
private def box12587_11_gram2_run32 : Option (Grid 12) := box12587_11_gram2_run32Rows.map Grid.ofRows
private theorem box12587_11_gram2_run32_eq : (box12587_11_gram2_run0.bind (run row12587Orientation.signs 19 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b95073)) = box12587_11_gram2_run32 := by decide +kernel

private theorem box12587_11_gram2_run : box12587_11_gram1_left.bind (run row12587Orientation.signs 51 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b9507361527081403132402130659742a5a26553a45394a1945194b384b49371839143814343a14031324096ba43a8ba98b49893a791a7659795a451a487a3a173a943) = box12587_11_gram2_run32 :=
  run_from_eq row12587Orientation.signs 32 19 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b9507361527081403132402130659742a5a26553a45394a1945194b384b49371839143814343a14031324096ba43a8ba98b49893a791a7659795a451a487a3a173a943 box12587_11_gram2_run0_eq (box12587_11_gram2_run32_eq)

def box12587_11_gram2 : Tree 12 := .close 51 0x6043605240314360634064b9b498b49350734063984360435362605263a143a164ba64b9507361527081403132402130659742a5a26553a45394a1945194b384b49371839143814343a14031324096ba43a8ba98b49893a791a7659795a451a487a3a173a943
private theorem box12587_11_gram2_checked : box12587_11_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12587_11_gram2_run (by decide +kernel)

private def box12587_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram1_right.bind (run row12587Orientation.signs 17 0x65a2213063a864a542a5a2655394864365a2659764a595a490848493a98393a763a7))).map Grid.toRows)
private def box12587_11_gram3_run0 : Option (Grid 12) := box12587_11_gram3_run0Rows.map Grid.ofRows
private theorem box12587_11_gram3_run0_eq : (box12587_11_gram1_right.bind (run row12587Orientation.signs 17 0x65a2213063a864a542a5a2655394864365a2659764a595a490848493a98393a763a7)) = box12587_11_gram3_run0 := by decide +kernel

private theorem box12587_11_gram3_run : box12587_11_gram1_right.bind (run row12587Orientation.signs 17 0x65a2213063a864a542a5a2655394864365a2659764a595a490848493a98393a763a7) = box12587_11_gram3_run0 :=
  box12587_11_gram3_run0_eq

private def box12587_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_11_gram3_run0 0 0 3 4 (50049143073933) false).map Grid.toRows)
private def box12587_11_gram3_left : Option (Grid 12) := box12587_11_gram3_leftRows.map Grid.ofRows
private theorem box12587_11_gram3_left_eq : splitChild? row12587Orientation.signs box12587_11_gram3_run0 0 0 3 4 (50049143073933) false = box12587_11_gram3_left := by decide +kernel

private def box12587_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_11_gram3_run0 0 0 3 4 (50049143073933) true).map Grid.toRows)
private def box12587_11_gram3_right : Option (Grid 12) := box12587_11_gram3_rightRows.map Grid.ofRows
private theorem box12587_11_gram3_right_eq : splitChild? row12587Orientation.signs box12587_11_gram3_run0 0 0 3 4 (50049143073933) true = box12587_11_gram3_right := by decide +kernel

private def box12587_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram3_left.bind (run row12587Orientation.signs 32 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a86597507342538543536296a1324053a8659742538543615296a1213053a88543536261523240213063a853a85194859370939843864391439043536240313240))).map Grid.toRows)
private def box12587_11_gram4_run0 : Option (Grid 12) := box12587_11_gram4_run0Rows.map Grid.ofRows
private theorem box12587_11_gram4_run0_eq : (box12587_11_gram3_left.bind (run row12587Orientation.signs 32 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a86597507342538543536296a1324053a8659742538543615296a1213053a88543536261523240213063a853a85194859370939843864391439043536240313240)) = box12587_11_gram4_run0 := by decide +kernel

private def box12587_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram4_run0.bind (run row12587Orientation.signs 16 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a8))).map Grid.toRows)
private def box12587_11_gram4_run32 : Option (Grid 12) := box12587_11_gram4_run32Rows.map Grid.ofRows
private theorem box12587_11_gram4_run32_eq : (box12587_11_gram4_run0.bind (run row12587Orientation.signs 16 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a8)) = box12587_11_gram4_run32 := by decide +kernel

private theorem box12587_11_gram4_run : box12587_11_gram3_left.bind (run row12587Orientation.signs 48 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a86597507342538543536296a1324053a8659742538543615296a1213053a88543536261523240213063a853a85194859370939843864391439043536240313240) = box12587_11_gram4_run32 :=
  run_from_eq row12587Orientation.signs 32 16 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a86597507342538543536296a1324053a8659742538543615296a1213053a88543536261523240213063a853a85194859370939843864391439043536240313240 box12587_11_gram4_run0_eq (box12587_11_gram4_run32_eq)

def box12587_11_gram4 : Tree 12 := .close 48 0x907690a4a954a05496b3a07360737063954353625062635260526032324053a86597507342538543536296a1324053a8659742538543615296a1213053a88543536261523240213063a853a85194859370939843864391439043536240313240
private theorem box12587_11_gram4_checked : box12587_11_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12587_11_gram4_run (by decide +kernel)

private def box12587_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram3_right.bind (run row12587Orientation.signs 14 0x60426032423140313240214021304320421064b9b498b49332414031))).map Grid.toRows)
private def box12587_11_gram5_run0 : Option (Grid 12) := box12587_11_gram5_run0Rows.map Grid.ofRows
private theorem box12587_11_gram5_run0_eq : (box12587_11_gram3_right.bind (run row12587Orientation.signs 14 0x60426032423140313240214021304320421064b9b498b49332414031)) = box12587_11_gram5_run0 := by decide +kernel

private theorem box12587_11_gram5_run : box12587_11_gram3_right.bind (run row12587Orientation.signs 14 0x60426032423140313240214021304320421064b9b498b49332414031) = box12587_11_gram5_run0 :=
  box12587_11_gram5_run0_eq

def box12587_11_gram5 : Tree 12 := .close 14 0x60426032423140313240214021304320421064b9b498b49332414031
private theorem box12587_11_gram5_checked : box12587_11_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_11_gram5_run (by decide +kernel)

def box12587_11_gram3 : Tree 12 := .split 17 0x65a2213063a864a542a5a2655394864365a2659764a595a490848493a98393a763a7 3 4 (50049143073933) box12587_11_gram4 box12587_11_gram5
private theorem box12587_11_gram3_checked : box12587_11_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_11_gram3_run box12587_11_gram3_left_eq box12587_11_gram3_right_eq box12587_11_gram4_checked box12587_11_gram5_checked

def box12587_11_gram1 : Tree 12 := .split 2 0x96baa943 3 10 (-166445724139624) box12587_11_gram2 box12587_11_gram3
private theorem box12587_11_gram1_checked : box12587_11_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_11_gram1_run box12587_11_gram1_left_eq box12587_11_gram1_right_eq box12587_11_gram2_checked box12587_11_gram3_checked

private def box12587_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_11_gram0_right.bind (run row12587Orientation.signs 12 0xa395539495a3a9539543536263a863a76597968787a3a983))).map Grid.toRows)
private def box12587_11_gram6_run0 : Option (Grid 12) := box12587_11_gram6_run0Rows.map Grid.ofRows
private theorem box12587_11_gram6_run0_eq : (box12587_11_gram0_right.bind (run row12587Orientation.signs 12 0xa395539495a3a9539543536263a863a76597968787a3a983)) = box12587_11_gram6_run0 := by decide +kernel

private theorem box12587_11_gram6_run : box12587_11_gram0_right.bind (run row12587Orientation.signs 12 0xa395539495a3a9539543536263a863a76597968787a3a983) = box12587_11_gram6_run0 :=
  box12587_11_gram6_run0_eq

def box12587_11_gram6 : Tree 12 := .close 12 0xa395539495a3a9539543536263a863a76597968787a3a983
private theorem box12587_11_gram6_checked : box12587_11_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_11_gram6_run (by decide +kernel)

def box12587_11_gram0 : Tree 12 := .split 17 0x403132404398984340313210439861a742a5a2655394a984b3849083984365a24381 3 10 (-124670334257540) box12587_11_gram1 box12587_11_gram6
private theorem box12587_11_gram0_checked : box12587_11_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_11_start = true :=
  Tree.checkToFrom_split_eq box12587_11_gram0_run box12587_11_gram0_left_eq box12587_11_gram0_right_eq box12587_11_gram1_checked box12587_11_gram6_checked

def box12587_11 : CoherenceTree 12 := .box box12587_11_gram0

theorem box12587_11_checked : box12587_11.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12587_11_gram0)
    box12587_11_start_eq box12587_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
