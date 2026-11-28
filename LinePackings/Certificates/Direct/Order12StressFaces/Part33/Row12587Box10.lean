module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12587_10_start : Option (Grid 12) := box12587_10_startRows.map Grid.ofRows
private theorem box12587_10_start_eq : (some (angleStart row12587Pattern row12587Cuts (207482242207841, 207851678114774))) = box12587_10_start := by decide +kernel

private def box12587_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_start.bind (run row12587Orientation.signs 19 0x32404398b4938193984340313210439842a5a2655394a984b384b49390839843814365a24381))).map Grid.toRows)
private def box12587_10_gram0_run0 : Option (Grid 12) := box12587_10_gram0_run0Rows.map Grid.ofRows
private theorem box12587_10_gram0_run0_eq : (box12587_10_start.bind (run row12587Orientation.signs 19 0x32404398b4938193984340313210439842a5a2655394a984b384b49390839843814365a24381)) = box12587_10_gram0_run0 := by decide +kernel

private theorem box12587_10_gram0_run : box12587_10_start.bind (run row12587Orientation.signs 19 0x32404398b4938193984340313210439842a5a2655394a984b384b49390839843814365a24381) = box12587_10_gram0_run0 :=
  box12587_10_gram0_run0_eq

private def box12587_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram0_run0 0 0 3 10 (-123215625893067) false).map Grid.toRows)
private def box12587_10_gram0_left : Option (Grid 12) := box12587_10_gram0_leftRows.map Grid.ofRows
private theorem box12587_10_gram0_left_eq : splitChild? row12587Orientation.signs box12587_10_gram0_run0 0 0 3 10 (-123215625893067) false = box12587_10_gram0_left := by decide +kernel

private def box12587_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram0_run0 0 0 3 10 (-123215625893067) true).map Grid.toRows)
private def box12587_10_gram0_right : Option (Grid 12) := box12587_10_gram0_rightRows.map Grid.ofRows
private theorem box12587_10_gram0_right_eq : splitChild? row12587Orientation.signs box12587_10_gram0_run0 0 0 3 10 (-123215625893067) true = box12587_10_gram0_right := by decide +kernel

private def box12587_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943))).map Grid.toRows)
private def box12587_10_gram1_run0 : Option (Grid 12) := box12587_10_gram1_run0Rows.map Grid.ofRows
private theorem box12587_10_gram1_run0_eq : (box12587_10_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943)) = box12587_10_gram1_run0 := by decide +kernel

private theorem box12587_10_gram1_run : box12587_10_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943) = box12587_10_gram1_run0 :=
  box12587_10_gram1_run0_eq

private def box12587_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram1_run0 0 0 3 10 (-165533652003921) false).map Grid.toRows)
private def box12587_10_gram1_left : Option (Grid 12) := box12587_10_gram1_leftRows.map Grid.ofRows
private theorem box12587_10_gram1_left_eq : splitChild? row12587Orientation.signs box12587_10_gram1_run0 0 0 3 10 (-165533652003921) false = box12587_10_gram1_left := by decide +kernel

private def box12587_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram1_run0 0 0 3 10 (-165533652003921) true).map Grid.toRows)
private def box12587_10_gram1_right : Option (Grid 12) := box12587_10_gram1_rightRows.map Grid.ofRows
private theorem box12587_10_gram1_right_eq : splitChild? row12587Orientation.signs box12587_10_gram1_run0 0 0 3 10 (-165533652003921) true = box12587_10_gram1_right := by decide +kernel

private def box12587_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram1_left.bind (run row12587Orientation.signs 32 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031213086ba64ba64b9ba98b498a6976597a26553a45394519474837183817350739843814343a17081324096ba659795a453a451a487a3a173a9439143814343a1))).map Grid.toRows)
private def box12587_10_gram2_run0 : Option (Grid 12) := box12587_10_gram2_run0Rows.map Grid.ofRows
private theorem box12587_10_gram2_run0_eq : (box12587_10_gram1_left.bind (run row12587Orientation.signs 32 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031213086ba64ba64b9ba98b498a6976597a26553a45394519474837183817350739843814343a17081324096ba659795a453a451a487a3a173a9439143814343a1)) = box12587_10_gram2_run0 := by decide +kernel

private def box12587_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram2_run0.bind (run row12587Orientation.signs 32 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031))).map Grid.toRows)
private def box12587_10_gram2_run32 : Option (Grid 12) := box12587_10_gram2_run32Rows.map Grid.ofRows
private theorem box12587_10_gram2_run32_eq : (box12587_10_gram2_run0.bind (run row12587Orientation.signs 32 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031)) = box12587_10_gram2_run32 := by decide +kernel

private def box12587_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram2_run32.bind (run row12587Orientation.signs 4 0x74a67496749596a4))).map Grid.toRows)
private def box12587_10_gram2_run64 : Option (Grid 12) := box12587_10_gram2_run64Rows.map Grid.ofRows
private theorem box12587_10_gram2_run64_eq : (box12587_10_gram2_run32.bind (run row12587Orientation.signs 4 0x74a67496749596a4)) = box12587_10_gram2_run64 := by decide +kernel

private theorem box12587_10_gram2_run : box12587_10_gram1_left.bind (run row12587Orientation.signs 68 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031213086ba64ba64b9ba98b498a6976597a26553a45394519474837183817350739843814343a17081324096ba659795a453a451a487a3a173a9439143814343a1) = box12587_10_gram2_run64 :=
  run_from_eq row12587Orientation.signs 32 36 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031213086ba64ba64b9ba98b498a6976597a26553a45394519474837183817350739843814343a17081324096ba659795a453a451a487a3a173a9439143814343a1 box12587_10_gram2_run0_eq (run_from_eq row12587Orientation.signs 32 4 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031 box12587_10_gram2_run32_eq (box12587_10_gram2_run64_eq))

def box12587_10_gram2 : Tree 12 := .close 68 0x74a67496749596a495a4a694a96464306043605263a1403161a064b9b49850739843a0435362605263a143a161a0324042a5a2656084a173a0735073a04365a26152605270814031213086ba64ba64b9ba98b498a6976597a26553a45394519474837183817350739843814343a17081324096ba659795a453a451a487a3a173a9439143814343a1
private theorem box12587_10_gram2_checked : box12587_10_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12587_10_gram2_run (by decide +kernel)

private def box12587_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram1_right.bind (run row12587Orientation.signs 9 0x9081213064a5659795a4a983914393a763a7))).map Grid.toRows)
private def box12587_10_gram3_run0 : Option (Grid 12) := box12587_10_gram3_run0Rows.map Grid.ofRows
private theorem box12587_10_gram3_run0_eq : (box12587_10_gram1_right.bind (run row12587Orientation.signs 9 0x9081213064a5659795a4a983914393a763a7)) = box12587_10_gram3_run0 := by decide +kernel

private theorem box12587_10_gram3_run : box12587_10_gram1_right.bind (run row12587Orientation.signs 9 0x9081213064a5659795a4a983914393a763a7) = box12587_10_gram3_run0 :=
  box12587_10_gram3_run0_eq

private def box12587_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram3_run0 0 0 3 4 (51883833561901) false).map Grid.toRows)
private def box12587_10_gram3_left : Option (Grid 12) := box12587_10_gram3_leftRows.map Grid.ofRows
private theorem box12587_10_gram3_left_eq : splitChild? row12587Orientation.signs box12587_10_gram3_run0 0 0 3 4 (51883833561901) false = box12587_10_gram3_left := by decide +kernel

private def box12587_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram3_run0 0 0 3 4 (51883833561901) true).map Grid.toRows)
private def box12587_10_gram3_right : Option (Grid 12) := box12587_10_gram3_rightRows.map Grid.ofRows
private theorem box12587_10_gram3_right_eq : splitChild? row12587Orientation.signs box12587_10_gram3_run0 0 0 3 4 (51883833561901) true = box12587_10_gram3_right := by decide +kernel

private def box12587_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram3_left.bind (run row12587Orientation.signs 14 0x859353a8859353a885935362324063a8b49870939843814390434031))).map Grid.toRows)
private def box12587_10_gram4_run0 : Option (Grid 12) := box12587_10_gram4_run0Rows.map Grid.ofRows
private theorem box12587_10_gram4_run0_eq : (box12587_10_gram3_left.bind (run row12587Orientation.signs 14 0x859353a8859353a885935362324063a8b49870939843814390434031)) = box12587_10_gram4_run0 := by decide +kernel

private theorem box12587_10_gram4_run : box12587_10_gram3_left.bind (run row12587Orientation.signs 14 0x859353a8859353a885935362324063a8b49870939843814390434031) = box12587_10_gram4_run0 :=
  box12587_10_gram4_run0_eq

private def box12587_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram4_run0 0 0 3 10 (-144374638948494) false).map Grid.toRows)
private def box12587_10_gram4_left : Option (Grid 12) := box12587_10_gram4_leftRows.map Grid.ofRows
private theorem box12587_10_gram4_left_eq : splitChild? row12587Orientation.signs box12587_10_gram4_run0 0 0 3 10 (-144374638948494) false = box12587_10_gram4_left := by decide +kernel

private def box12587_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_10_gram4_run0 0 0 3 10 (-144374638948494) true).map Grid.toRows)
private def box12587_10_gram4_right : Option (Grid 12) := box12587_10_gram4_rightRows.map Grid.ofRows
private theorem box12587_10_gram4_right_eq : splitChild? row12587Orientation.signs box12587_10_gram4_run0 0 0 3 10 (-144374638948494) true = box12587_10_gram4_right := by decide +kernel

private def box12587_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram4_left.bind (run row12587Orientation.signs 25 0x7063604363526052324064b953a86597639742a5a26550a485937093a0735362708196ba63b993a76597968795a487a3a943))).map Grid.toRows)
private def box12587_10_gram5_run0 : Option (Grid 12) := box12587_10_gram5_run0Rows.map Grid.ofRows
private theorem box12587_10_gram5_run0_eq : (box12587_10_gram4_left.bind (run row12587Orientation.signs 25 0x7063604363526052324064b953a86597639742a5a26550a485937093a0735362708196ba63b993a76597968795a487a3a943)) = box12587_10_gram5_run0 := by decide +kernel

private theorem box12587_10_gram5_run : box12587_10_gram4_left.bind (run row12587Orientation.signs 25 0x7063604363526052324064b953a86597639742a5a26550a485937093a0735362708196ba63b993a76597968795a487a3a943) = box12587_10_gram5_run0 :=
  box12587_10_gram5_run0_eq

def box12587_10_gram5 : Tree 12 := .close 25 0x7063604363526052324064b953a86597639742a5a26550a485937093a0735362708196ba63b993a76597968795a487a3a943
private theorem box12587_10_gram5_checked : box12587_10_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box12587_10_gram5_run (by decide +kernel)

private def box12587_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram4_right.bind (run row12587Orientation.signs 15 0x604363526052603264b963a853a863a76597968795a450a487a3a983a073))).map Grid.toRows)
private def box12587_10_gram6_run0 : Option (Grid 12) := box12587_10_gram6_run0Rows.map Grid.ofRows
private theorem box12587_10_gram6_run0_eq : (box12587_10_gram4_right.bind (run row12587Orientation.signs 15 0x604363526052603264b963a853a863a76597968795a450a487a3a983a073)) = box12587_10_gram6_run0 := by decide +kernel

private theorem box12587_10_gram6_run : box12587_10_gram4_right.bind (run row12587Orientation.signs 15 0x604363526052603264b963a853a863a76597968795a450a487a3a983a073) = box12587_10_gram6_run0 :=
  box12587_10_gram6_run0_eq

def box12587_10_gram6 : Tree 12 := .close 15 0x604363526052603264b963a853a863a76597968795a450a487a3a983a073
private theorem box12587_10_gram6_checked : box12587_10_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box12587_10_gram6_run (by decide +kernel)

def box12587_10_gram4 : Tree 12 := .split 14 0x859353a8859353a885935362324063a8b49870939843814390434031 3 10 (-144374638948494) box12587_10_gram5 box12587_10_gram6
private theorem box12587_10_gram4_checked : box12587_10_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12587_10_gram4_run box12587_10_gram4_left_eq box12587_10_gram4_right_eq box12587_10_gram5_checked box12587_10_gram6_checked

private def box12587_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram3_right.bind (run row12587Orientation.signs 14 0x60426032423140313240214021304320421064b9b498984332414031))).map Grid.toRows)
private def box12587_10_gram7_run0 : Option (Grid 12) := box12587_10_gram7_run0Rows.map Grid.ofRows
private theorem box12587_10_gram7_run0_eq : (box12587_10_gram3_right.bind (run row12587Orientation.signs 14 0x60426032423140313240214021304320421064b9b498984332414031)) = box12587_10_gram7_run0 := by decide +kernel

private theorem box12587_10_gram7_run : box12587_10_gram3_right.bind (run row12587Orientation.signs 14 0x60426032423140313240214021304320421064b9b498984332414031) = box12587_10_gram7_run0 :=
  box12587_10_gram7_run0_eq

def box12587_10_gram7 : Tree 12 := .close 14 0x60426032423140313240214021304320421064b9b498984332414031
private theorem box12587_10_gram7_checked : box12587_10_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_10_gram7_run (by decide +kernel)

def box12587_10_gram3 : Tree 12 := .split 9 0x9081213064a5659795a4a983914393a763a7 3 4 (51883833561901) box12587_10_gram4 box12587_10_gram7
private theorem box12587_10_gram3_checked : box12587_10_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_10_gram3_run box12587_10_gram3_left_eq box12587_10_gram3_right_eq box12587_10_gram4_checked box12587_10_gram7_checked

def box12587_10_gram1 : Tree 12 := .split 2 0x96baa943 3 10 (-165533652003921) box12587_10_gram2 box12587_10_gram3
private theorem box12587_10_gram1_checked : box12587_10_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_10_gram1_run box12587_10_gram1_left_eq box12587_10_gram1_right_eq box12587_10_gram2_checked box12587_10_gram3_checked

private def box12587_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_10_gram0_right.bind (run row12587Orientation.signs 15 0xa395937595a45394a95495a3a9539543536263a863a76597968787a3a983))).map Grid.toRows)
private def box12587_10_gram8_run0 : Option (Grid 12) := box12587_10_gram8_run0Rows.map Grid.ofRows
private theorem box12587_10_gram8_run0_eq : (box12587_10_gram0_right.bind (run row12587Orientation.signs 15 0xa395937595a45394a95495a3a9539543536263a863a76597968787a3a983)) = box12587_10_gram8_run0 := by decide +kernel

private theorem box12587_10_gram8_run : box12587_10_gram0_right.bind (run row12587Orientation.signs 15 0xa395937595a45394a95495a3a9539543536263a863a76597968787a3a983) = box12587_10_gram8_run0 :=
  box12587_10_gram8_run0_eq

def box12587_10_gram8 : Tree 12 := .close 15 0xa395937595a45394a95495a3a9539543536263a863a76597968787a3a983
private theorem box12587_10_gram8_checked : box12587_10_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_10_gram8_run (by decide +kernel)

def box12587_10_gram0 : Tree 12 := .split 19 0x32404398b4938193984340313210439842a5a2655394a984b384b49390839843814365a24381 3 10 (-123215625893067) box12587_10_gram1 box12587_10_gram8
private theorem box12587_10_gram0_checked : box12587_10_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_10_start = true :=
  Tree.checkToFrom_split_eq box12587_10_gram0_run box12587_10_gram0_left_eq box12587_10_gram0_right_eq box12587_10_gram1_checked box12587_10_gram8_checked

def box12587_10 : CoherenceTree 12 := .box box12587_10_gram0

theorem box12587_10_checked : box12587_10.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12587_10_gram0)
    box12587_10_start_eq box12587_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
