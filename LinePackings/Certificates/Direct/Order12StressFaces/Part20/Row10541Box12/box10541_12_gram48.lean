module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box12.Bounds

/-! # Gram checks for row 10541 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram0_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_12_gram48_run0 : Option (Grid 12) := box10541_12_gram48_run0Rows.map Grid.ofRows
private theorem box10541_12_gram48_run0_eq : (box10541_12_gram0_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_12_gram48_run0 := by decide +kernel

private theorem box10541_12_gram48_run : box10541_12_gram0_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_12_gram48_run0 :=
  box10541_12_gram48_run0_eq

private def box10541_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram48_run0 0 0 4 6 (-117589355706549) false).map Grid.toRows)
private def box10541_12_gram48_left : Option (Grid 12) := box10541_12_gram48_leftRows.map Grid.ofRows
private theorem box10541_12_gram48_left_eq : splitChild? row10541Orientation.signs box10541_12_gram48_run0 0 0 4 6 (-117589355706549) false = box10541_12_gram48_left := by decide +kernel

private def box10541_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram48_run0 0 0 4 6 (-117589355706549) true).map Grid.toRows)
private def box10541_12_gram48_right : Option (Grid 12) := box10541_12_gram48_rightRows.map Grid.ofRows
private theorem box10541_12_gram48_right_eq : splitChild? row10541Orientation.signs box10541_12_gram48_run0 0 0 4 6 (-117589355706549) true = box10541_12_gram48_right := by decide +kernel

private def box10541_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram48_left.bind (run row10541Orientation.signs 1 0x4380))).map Grid.toRows)
private def box10541_12_gram49_run0 : Option (Grid 12) := box10541_12_gram49_run0Rows.map Grid.ofRows
private theorem box10541_12_gram49_run0_eq : (box10541_12_gram48_left.bind (run row10541Orientation.signs 1 0x4380)) = box10541_12_gram49_run0 := by decide +kernel

private theorem box10541_12_gram49_run : box10541_12_gram48_left.bind (run row10541Orientation.signs 1 0x4380) = box10541_12_gram49_run0 :=
  box10541_12_gram49_run0_eq

private def box10541_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram49_run0 0 0 3 4 (98204828934548) false).map Grid.toRows)
private def box10541_12_gram49_left : Option (Grid 12) := box10541_12_gram49_leftRows.map Grid.ofRows
private theorem box10541_12_gram49_left_eq : splitChild? row10541Orientation.signs box10541_12_gram49_run0 0 0 3 4 (98204828934548) false = box10541_12_gram49_left := by decide +kernel

private def box10541_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram49_run0 0 0 3 4 (98204828934548) true).map Grid.toRows)
private def box10541_12_gram49_right : Option (Grid 12) := box10541_12_gram49_rightRows.map Grid.ofRows
private theorem box10541_12_gram49_right_eq : splitChild? row10541Orientation.signs box10541_12_gram49_run0 0 0 3 4 (98204828934548) true = box10541_12_gram49_right := by decide +kernel

private def box10541_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram49_left.bind (run row10541Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box10541_12_gram50_run0 : Option (Grid 12) := box10541_12_gram50_run0Rows.map Grid.ofRows
private theorem box10541_12_gram50_run0_eq : (box10541_12_gram49_left.bind (run row10541Orientation.signs 2 0x90414031)) = box10541_12_gram50_run0 := by decide +kernel

private theorem box10541_12_gram50_run : box10541_12_gram49_left.bind (run row10541Orientation.signs 2 0x90414031) = box10541_12_gram50_run0 :=
  box10541_12_gram50_run0_eq

private def box10541_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram50_run0 0 0 3 6 (163089952817594) false).map Grid.toRows)
private def box10541_12_gram50_left : Option (Grid 12) := box10541_12_gram50_leftRows.map Grid.ofRows
private theorem box10541_12_gram50_left_eq : splitChild? row10541Orientation.signs box10541_12_gram50_run0 0 0 3 6 (163089952817594) false = box10541_12_gram50_left := by decide +kernel

private def box10541_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram50_run0 0 0 3 6 (163089952817594) true).map Grid.toRows)
private def box10541_12_gram50_right : Option (Grid 12) := box10541_12_gram50_rightRows.map Grid.ofRows
private theorem box10541_12_gram50_right_eq : splitChild? row10541Orientation.signs box10541_12_gram50_run0 0 0 3 6 (163089952817594) true = box10541_12_gram50_right := by decide +kernel

private def box10541_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram50_left.bind (run row10541Orientation.signs 3 0x607372637063))).map Grid.toRows)
private def box10541_12_gram51_run0 : Option (Grid 12) := box10541_12_gram51_run0Rows.map Grid.ofRows
private theorem box10541_12_gram51_run0_eq : (box10541_12_gram50_left.bind (run row10541Orientation.signs 3 0x607372637063)) = box10541_12_gram51_run0 := by decide +kernel

private theorem box10541_12_gram51_run : box10541_12_gram50_left.bind (run row10541Orientation.signs 3 0x607372637063) = box10541_12_gram51_run0 :=
  box10541_12_gram51_run0_eq

private def box10541_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram51_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram51_left : Option (Grid 12) := box10541_12_gram51_leftRows.map Grid.ofRows
private theorem box10541_12_gram51_left_eq : splitChild? row10541Orientation.signs box10541_12_gram51_run0 0 0 4 6 (-163089952817595) false = box10541_12_gram51_left := by decide +kernel

private def box10541_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram51_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram51_right : Option (Grid 12) := box10541_12_gram51_rightRows.map Grid.ofRows
private theorem box10541_12_gram51_right_eq : splitChild? row10541Orientation.signs box10541_12_gram51_run0 0 0 4 6 (-163089952817595) true = box10541_12_gram51_right := by decide +kernel

private def box10541_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram51_left.bind (run row10541Orientation.signs 1 0x7496))).map Grid.toRows)
private def box10541_12_gram52_run0 : Option (Grid 12) := box10541_12_gram52_run0Rows.map Grid.ofRows
private theorem box10541_12_gram52_run0_eq : (box10541_12_gram51_left.bind (run row10541Orientation.signs 1 0x7496)) = box10541_12_gram52_run0 := by decide +kernel

private theorem box10541_12_gram52_run : box10541_12_gram51_left.bind (run row10541Orientation.signs 1 0x7496) = box10541_12_gram52_run0 :=
  box10541_12_gram52_run0_eq

private def box10541_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram52_run0 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram52_left : Option (Grid 12) := box10541_12_gram52_leftRows.map Grid.ofRows
private theorem box10541_12_gram52_left_eq : splitChild? row10541Orientation.signs box10541_12_gram52_run0 0 0 3 4 (74642136876197) false = box10541_12_gram52_left := by decide +kernel

private def box10541_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram52_run0 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram52_right : Option (Grid 12) := box10541_12_gram52_rightRows.map Grid.ofRows
private theorem box10541_12_gram52_right_eq : splitChild? row10541Orientation.signs box10541_12_gram52_run0 0 0 3 4 (74642136876197) true = box10541_12_gram52_right := by decide +kernel

private def box10541_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram52_left.bind (run row10541Orientation.signs 9 0x803181434380803181434380408380439341))).map Grid.toRows)
private def box10541_12_gram53_run0 : Option (Grid 12) := box10541_12_gram53_run0Rows.map Grid.ofRows
private theorem box10541_12_gram53_run0_eq : (box10541_12_gram52_left.bind (run row10541Orientation.signs 9 0x803181434380803181434380408380439341)) = box10541_12_gram53_run0 := by decide +kernel

private theorem box10541_12_gram53_run : box10541_12_gram52_left.bind (run row10541Orientation.signs 9 0x803181434380803181434380408380439341) = box10541_12_gram53_run0 :=
  box10541_12_gram53_run0_eq

private def box10541_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram53_run0 0 0 3 6 (140339654262071) false).map Grid.toRows)
private def box10541_12_gram53_left : Option (Grid 12) := box10541_12_gram53_leftRows.map Grid.ofRows
private theorem box10541_12_gram53_left_eq : splitChild? row10541Orientation.signs box10541_12_gram53_run0 0 0 3 6 (140339654262071) false = box10541_12_gram53_left := by decide +kernel

private def box10541_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram53_run0 0 0 3 6 (140339654262071) true).map Grid.toRows)
private def box10541_12_gram53_right : Option (Grid 12) := box10541_12_gram53_rightRows.map Grid.ofRows
private theorem box10541_12_gram53_right_eq : splitChild? row10541Orientation.signs box10541_12_gram53_run0 0 0 3 6 (140339654262071) true = box10541_12_gram53_right := by decide +kernel

private def box10541_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram53_left.bind (run row10541Orientation.signs 5 0xa0432170743072637063))).map Grid.toRows)
private def box10541_12_gram54_run0 : Option (Grid 12) := box10541_12_gram54_run0Rows.map Grid.ofRows
private theorem box10541_12_gram54_run0_eq : (box10541_12_gram53_left.bind (run row10541Orientation.signs 5 0xa0432170743072637063)) = box10541_12_gram54_run0 := by decide +kernel

private theorem box10541_12_gram54_run : box10541_12_gram53_left.bind (run row10541Orientation.signs 5 0xa0432170743072637063) = box10541_12_gram54_run0 :=
  box10541_12_gram54_run0_eq

private def box10541_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram54_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box10541_12_gram54_left : Option (Grid 12) := box10541_12_gram54_leftRows.map Grid.ofRows
private theorem box10541_12_gram54_left_eq : splitChild? row10541Orientation.signs box10541_12_gram54_run0 0 0 4 6 (-185840251373118) false = box10541_12_gram54_left := by decide +kernel

private def box10541_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram54_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box10541_12_gram54_right : Option (Grid 12) := box10541_12_gram54_rightRows.map Grid.ofRows
private theorem box10541_12_gram54_right_eq : splitChild? row10541Orientation.signs box10541_12_gram54_run0 0 0 4 6 (-185840251373118) true = box10541_12_gram54_right := by decide +kernel

private def box10541_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram54_left.bind (run row10541Orientation.signs 18 0x9084906298a09270a094609490849764906292712170749698a4a96497647263a6433210))).map Grid.toRows)
private def box10541_12_gram55_run0 : Option (Grid 12) := box10541_12_gram55_run0Rows.map Grid.ofRows
private theorem box10541_12_gram55_run0_eq : (box10541_12_gram54_left.bind (run row10541Orientation.signs 18 0x9084906298a09270a094609490849764906292712170749698a4a96497647263a6433210)) = box10541_12_gram55_run0 := by decide +kernel

private theorem box10541_12_gram55_run : box10541_12_gram54_left.bind (run row10541Orientation.signs 18 0x9084906298a09270a094609490849764906292712170749698a4a96497647263a6433210) = box10541_12_gram55_run0 :=
  box10541_12_gram55_run0_eq

def box10541_12_gram55 : Tree 12 := .close 18 0x9084906298a09270a094609490849764906292712170749698a4a96497647263a6433210
private theorem box10541_12_gram55_checked : box10541_12_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram55_run (by decide +kernel)

private def box10541_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram54_right.bind (run row10541Orientation.signs 10 0x9310937690849062987192719761613097646043))).map Grid.toRows)
private def box10541_12_gram56_run0 : Option (Grid 12) := box10541_12_gram56_run0Rows.map Grid.ofRows
private theorem box10541_12_gram56_run0_eq : (box10541_12_gram54_right.bind (run row10541Orientation.signs 10 0x9310937690849062987192719761613097646043)) = box10541_12_gram56_run0 := by decide +kernel

private theorem box10541_12_gram56_run : box10541_12_gram54_right.bind (run row10541Orientation.signs 10 0x9310937690849062987192719761613097646043) = box10541_12_gram56_run0 :=
  box10541_12_gram56_run0_eq

def box10541_12_gram56 : Tree 12 := .close 10 0x9310937690849062987192719761613097646043
private theorem box10541_12_gram56_checked : box10541_12_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram56_run (by decide +kernel)

def box10541_12_gram54 : Tree 12 := .split 5 0xa0432170743072637063 4 6 (-185840251373118) box10541_12_gram55 box10541_12_gram56
private theorem box10541_12_gram54_checked : box10541_12_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram54_run box10541_12_gram54_left_eq box10541_12_gram54_right_eq box10541_12_gram55_checked box10541_12_gram56_checked

private def box10541_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram53_right.bind (run row10541Orientation.signs 32 0x9062927197612170219690849764726374326132927198a02170324021404296a07372636143a043906292714380427042103210a38797648031217087307430a964607372637063a64381434380))).map Grid.toRows)
private def box10541_12_gram57_run0 : Option (Grid 12) := box10541_12_gram57_run0Rows.map Grid.ofRows
private theorem box10541_12_gram57_run0_eq : (box10541_12_gram53_right.bind (run row10541Orientation.signs 32 0x9062927197612170219690849764726374326132927198a02170324021404296a07372636143a043906292714380427042103210a38797648031217087307430a964607372637063a64381434380)) = box10541_12_gram57_run0 := by decide +kernel

private def box10541_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram57_run0.bind (run row10541Orientation.signs 7 0x9062927197612170219690849764))).map Grid.toRows)
private def box10541_12_gram57_run32 : Option (Grid 12) := box10541_12_gram57_run32Rows.map Grid.ofRows
private theorem box10541_12_gram57_run32_eq : (box10541_12_gram57_run0.bind (run row10541Orientation.signs 7 0x9062927197612170219690849764)) = box10541_12_gram57_run32 := by decide +kernel

private theorem box10541_12_gram57_run : box10541_12_gram53_right.bind (run row10541Orientation.signs 39 0x9062927197612170219690849764726374326132927198a02170324021404296a07372636143a043906292714380427042103210a38797648031217087307430a964607372637063a64381434380) = box10541_12_gram57_run32 :=
  run_from_eq row10541Orientation.signs 32 7 0x9062927197612170219690849764726374326132927198a02170324021404296a07372636143a043906292714380427042103210a38797648031217087307430a964607372637063a64381434380 box10541_12_gram57_run0_eq (box10541_12_gram57_run32_eq)

def box10541_12_gram57 : Tree 12 := .close 39 0x9062927197612170219690849764726374326132927198a02170324021404296a07372636143a043906292714380427042103210a38797648031217087307430a964607372637063a64381434380
private theorem box10541_12_gram57_checked : box10541_12_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram57_run (by decide +kernel)

def box10541_12_gram53 : Tree 12 := .split 9 0x803181434380803181434380408380439341 3 6 (140339654262071) box10541_12_gram54 box10541_12_gram57
private theorem box10541_12_gram53_checked : box10541_12_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram53_run box10541_12_gram53_left_eq box10541_12_gram53_right_eq box10541_12_gram54_checked box10541_12_gram57_checked

private def box10541_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram52_right.bind (run row10541Orientation.signs 5 0xa964a6438143a0434031))).map Grid.toRows)
private def box10541_12_gram58_run0 : Option (Grid 12) := box10541_12_gram58_run0Rows.map Grid.ofRows
private theorem box10541_12_gram58_run0_eq : (box10541_12_gram52_right.bind (run row10541Orientation.signs 5 0xa964a6438143a0434031)) = box10541_12_gram58_run0 := by decide +kernel

private theorem box10541_12_gram58_run : box10541_12_gram52_right.bind (run row10541Orientation.signs 5 0xa964a6438143a0434031) = box10541_12_gram58_run0 :=
  box10541_12_gram58_run0_eq

private def box10541_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram58_run0 0 0 3 6 (140339654262071) false).map Grid.toRows)
private def box10541_12_gram58_left : Option (Grid 12) := box10541_12_gram58_leftRows.map Grid.ofRows
private theorem box10541_12_gram58_left_eq : splitChild? row10541Orientation.signs box10541_12_gram58_run0 0 0 3 6 (140339654262071) false = box10541_12_gram58_left := by decide +kernel

private def box10541_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram58_run0 0 0 3 6 (140339654262071) true).map Grid.toRows)
private def box10541_12_gram58_right : Option (Grid 12) := box10541_12_gram58_rightRows.map Grid.ofRows
private theorem box10541_12_gram58_right_eq : splitChild? row10541Orientation.signs box10541_12_gram58_run0 0 0 3 6 (140339654262071) true = box10541_12_gram58_right := by decide +kernel

private def box10541_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram58_left.bind (run row10541Orientation.signs 4 0x2170743072637063))).map Grid.toRows)
private def box10541_12_gram59_run0 : Option (Grid 12) := box10541_12_gram59_run0Rows.map Grid.ofRows
private theorem box10541_12_gram59_run0_eq : (box10541_12_gram58_left.bind (run row10541Orientation.signs 4 0x2170743072637063)) = box10541_12_gram59_run0 := by decide +kernel

private theorem box10541_12_gram59_run : box10541_12_gram58_left.bind (run row10541Orientation.signs 4 0x2170743072637063) = box10541_12_gram59_run0 :=
  box10541_12_gram59_run0_eq

private def box10541_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram59_run0 0 0 4 6 (-185840251373118) false).map Grid.toRows)
private def box10541_12_gram59_left : Option (Grid 12) := box10541_12_gram59_leftRows.map Grid.ofRows
private theorem box10541_12_gram59_left_eq : splitChild? row10541Orientation.signs box10541_12_gram59_run0 0 0 4 6 (-185840251373118) false = box10541_12_gram59_left := by decide +kernel

private def box10541_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram59_run0 0 0 4 6 (-185840251373118) true).map Grid.toRows)
private def box10541_12_gram59_right : Option (Grid 12) := box10541_12_gram59_rightRows.map Grid.ofRows
private theorem box10541_12_gram59_right_eq : splitChild? row10541Orientation.signs box10541_12_gram59_run0 0 0 4 6 (-185840251373118) true = box10541_12_gram59_right := by decide +kernel

private def box10541_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram59_left.bind (run row10541Orientation.signs 26 0x9180984091308130809493849084936290626032927198a032404296976490629271a041217097a67496a194a9647263a6433210))).map Grid.toRows)
private def box10541_12_gram60_run0 : Option (Grid 12) := box10541_12_gram60_run0Rows.map Grid.ofRows
private theorem box10541_12_gram60_run0_eq : (box10541_12_gram59_left.bind (run row10541Orientation.signs 26 0x9180984091308130809493849084936290626032927198a032404296976490629271a041217097a67496a194a9647263a6433210)) = box10541_12_gram60_run0 := by decide +kernel

private theorem box10541_12_gram60_run : box10541_12_gram59_left.bind (run row10541Orientation.signs 26 0x9180984091308130809493849084936290626032927198a032404296976490629271a041217097a67496a194a9647263a6433210) = box10541_12_gram60_run0 :=
  box10541_12_gram60_run0_eq

def box10541_12_gram60 : Tree 12 := .close 26 0x9180984091308130809493849084936290626032927198a032404296976490629271a041217097a67496a194a9647263a6433210
private theorem box10541_12_gram60_checked : box10541_12_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram60_run (by decide +kernel)

private def box10541_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram59_right.bind (run row10541Orientation.signs 24 0x9130931093849084936290629271976198a03240613042966094908490629271a041217098a4a194a964976472633210))).map Grid.toRows)
private def box10541_12_gram61_run0 : Option (Grid 12) := box10541_12_gram61_run0Rows.map Grid.ofRows
private theorem box10541_12_gram61_run0_eq : (box10541_12_gram59_right.bind (run row10541Orientation.signs 24 0x9130931093849084936290629271976198a03240613042966094908490629271a041217098a4a194a964976472633210)) = box10541_12_gram61_run0 := by decide +kernel

private theorem box10541_12_gram61_run : box10541_12_gram59_right.bind (run row10541Orientation.signs 24 0x9130931093849084936290629271976198a03240613042966094908490629271a041217098a4a194a964976472633210) = box10541_12_gram61_run0 :=
  box10541_12_gram61_run0_eq

def box10541_12_gram61 : Tree 12 := .close 24 0x9130931093849084936290629271976198a03240613042966094908490629271a041217098a4a194a964976472633210
private theorem box10541_12_gram61_checked : box10541_12_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram61_run (by decide +kernel)

def box10541_12_gram59 : Tree 12 := .split 4 0x2170743072637063 4 6 (-185840251373118) box10541_12_gram60 box10541_12_gram61
private theorem box10541_12_gram59_checked : box10541_12_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram59_run box10541_12_gram59_left_eq box10541_12_gram59_right_eq box10541_12_gram60_checked box10541_12_gram61_checked

private def box10541_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram58_right.bind (run row10541Orientation.signs 32 0x84909840809490849062927198a021709764726374a2906260329271423132404296976474a2927142702170743072633210a0732170a376726342637063a643))).map Grid.toRows)
private def box10541_12_gram62_run0 : Option (Grid 12) := box10541_12_gram62_run0Rows.map Grid.ofRows
private theorem box10541_12_gram62_run0_eq : (box10541_12_gram58_right.bind (run row10541Orientation.signs 32 0x84909840809490849062927198a021709764726374a2906260329271423132404296976474a2927142702170743072633210a0732170a376726342637063a643)) = box10541_12_gram62_run0 := by decide +kernel

private theorem box10541_12_gram62_run : box10541_12_gram58_right.bind (run row10541Orientation.signs 32 0x84909840809490849062927198a021709764726374a2906260329271423132404296976474a2927142702170743072633210a0732170a376726342637063a643) = box10541_12_gram62_run0 :=
  box10541_12_gram62_run0_eq

def box10541_12_gram62 : Tree 12 := .close 32 0x84909840809490849062927198a021709764726374a2906260329271423132404296976474a2927142702170743072633210a0732170a376726342637063a643
private theorem box10541_12_gram62_checked : box10541_12_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram62_run (by decide +kernel)

def box10541_12_gram58 : Tree 12 := .split 5 0xa964a6438143a0434031 3 6 (140339654262071) box10541_12_gram59 box10541_12_gram62
private theorem box10541_12_gram58_checked : box10541_12_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram58_run box10541_12_gram58_left_eq box10541_12_gram58_right_eq box10541_12_gram59_checked box10541_12_gram62_checked

def box10541_12_gram52 : Tree 12 := .split 1 0x7496 3 4 (74642136876197) box10541_12_gram53 box10541_12_gram58
private theorem box10541_12_gram52_checked : box10541_12_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram52_run box10541_12_gram52_left_eq box10541_12_gram52_right_eq box10541_12_gram53_checked box10541_12_gram58_checked

private theorem box10541_12_gram63_run : box10541_12_gram51_right.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram51_right :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram51_right

private def box10541_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram51_right 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram63_left : Option (Grid 12) := box10541_12_gram63_leftRows.map Grid.ofRows
private theorem box10541_12_gram63_left_eq : splitChild? row10541Orientation.signs box10541_12_gram51_right 0 0 3 4 (74642136876197) false = box10541_12_gram63_left := by decide +kernel

private def box10541_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram51_right 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram63_right : Option (Grid 12) := box10541_12_gram63_rightRows.map Grid.ofRows
private theorem box10541_12_gram63_right_eq : splitChild? row10541Orientation.signs box10541_12_gram51_right 0 0 3 4 (74642136876197) true = box10541_12_gram63_right := by decide +kernel

private def box10541_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram63_left.bind (run row10541Orientation.signs 31 0x3190934090439362906292403240429690629271423143802130726332404210429692718031213097647263814332607430604390414380408380439341))).map Grid.toRows)
private def box10541_12_gram64_run0 : Option (Grid 12) := box10541_12_gram64_run0Rows.map Grid.ofRows
private theorem box10541_12_gram64_run0_eq : (box10541_12_gram63_left.bind (run row10541Orientation.signs 31 0x3190934090439362906292403240429690629271423143802130726332404210429692718031213097647263814332607430604390414380408380439341)) = box10541_12_gram64_run0 := by decide +kernel

private theorem box10541_12_gram64_run : box10541_12_gram63_left.bind (run row10541Orientation.signs 31 0x3190934090439362906292403240429690629271423143802130726332404210429692718031213097647263814332607430604390414380408380439341) = box10541_12_gram64_run0 :=
  box10541_12_gram64_run0_eq

def box10541_12_gram64 : Tree 12 := .close 31 0x3190934090439362906292403240429690629271423143802130726332404210429692718031213097647263814332607430604390414380408380439341
private theorem box10541_12_gram64_checked : box10541_12_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram64_run (by decide +kernel)

private def box10541_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram63_right.bind (run row10541Orientation.signs 4 0x74304210a0434031))).map Grid.toRows)
private def box10541_12_gram65_run0 : Option (Grid 12) := box10541_12_gram65_run0Rows.map Grid.ofRows
private theorem box10541_12_gram65_run0_eq : (box10541_12_gram63_right.bind (run row10541Orientation.signs 4 0x74304210a0434031)) = box10541_12_gram65_run0 := by decide +kernel

private theorem box10541_12_gram65_run : box10541_12_gram63_right.bind (run row10541Orientation.signs 4 0x74304210a0434031) = box10541_12_gram65_run0 :=
  box10541_12_gram65_run0_eq

private def box10541_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram65_run0 0 0 4 6 (-140339654262072) false).map Grid.toRows)
private def box10541_12_gram65_left : Option (Grid 12) := box10541_12_gram65_leftRows.map Grid.ofRows
private theorem box10541_12_gram65_left_eq : splitChild? row10541Orientation.signs box10541_12_gram65_run0 0 0 4 6 (-140339654262072) false = box10541_12_gram65_left := by decide +kernel

private def box10541_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram65_run0 0 0 4 6 (-140339654262072) true).map Grid.toRows)
private def box10541_12_gram65_right : Option (Grid 12) := box10541_12_gram65_rightRows.map Grid.ofRows
private theorem box10541_12_gram65_right_eq : splitChild? row10541Orientation.signs box10541_12_gram65_run0 0 0 4 6 (-140339654262072) true = box10541_12_gram65_right := by decide +kernel

private def box10541_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram65_left.bind (run row10541Orientation.signs 20 0x90849062927198a0213072639062a0426032927142313240213072634263324042969271a9649764))).map Grid.toRows)
private def box10541_12_gram66_run0 : Option (Grid 12) := box10541_12_gram66_run0Rows.map Grid.ofRows
private theorem box10541_12_gram66_run0_eq : (box10541_12_gram65_left.bind (run row10541Orientation.signs 20 0x90849062927198a0213072639062a0426032927142313240213072634263324042969271a9649764)) = box10541_12_gram66_run0 := by decide +kernel

private theorem box10541_12_gram66_run : box10541_12_gram65_left.bind (run row10541Orientation.signs 20 0x90849062927198a0213072639062a0426032927142313240213072634263324042969271a9649764) = box10541_12_gram66_run0 :=
  box10541_12_gram66_run0_eq

def box10541_12_gram66 : Tree 12 := .close 20 0x90849062927198a0213072639062a0426032927142313240213072634263324042969271a9649764
private theorem box10541_12_gram66_checked : box10541_12_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram66_run (by decide +kernel)

private def box10541_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram65_right.bind (run row10541Orientation.signs 23 0x20966094908490629271976198a0613060439062a0426032927142313240213072634263324042969271a9649764))).map Grid.toRows)
private def box10541_12_gram67_run0 : Option (Grid 12) := box10541_12_gram67_run0Rows.map Grid.ofRows
private theorem box10541_12_gram67_run0_eq : (box10541_12_gram65_right.bind (run row10541Orientation.signs 23 0x20966094908490629271976198a0613060439062a0426032927142313240213072634263324042969271a9649764)) = box10541_12_gram67_run0 := by decide +kernel

private theorem box10541_12_gram67_run : box10541_12_gram65_right.bind (run row10541Orientation.signs 23 0x20966094908490629271976198a0613060439062a0426032927142313240213072634263324042969271a9649764) = box10541_12_gram67_run0 :=
  box10541_12_gram67_run0_eq

def box10541_12_gram67 : Tree 12 := .close 23 0x20966094908490629271976198a0613060439062a0426032927142313240213072634263324042969271a9649764
private theorem box10541_12_gram67_checked : box10541_12_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram67_run (by decide +kernel)

def box10541_12_gram65 : Tree 12 := .split 4 0x74304210a0434031 4 6 (-140339654262072) box10541_12_gram66 box10541_12_gram67
private theorem box10541_12_gram65_checked : box10541_12_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram63_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram65_run box10541_12_gram65_left_eq box10541_12_gram65_right_eq box10541_12_gram66_checked box10541_12_gram67_checked

def box10541_12_gram63 : Tree 12 := .split 0 0x0 3 4 (74642136876197) box10541_12_gram64 box10541_12_gram65
private theorem box10541_12_gram63_checked : box10541_12_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram63_run box10541_12_gram63_left_eq box10541_12_gram63_right_eq box10541_12_gram64_checked box10541_12_gram65_checked

def box10541_12_gram51 : Tree 12 := .split 3 0x607372637063 4 6 (-163089952817595) box10541_12_gram52 box10541_12_gram63
private theorem box10541_12_gram51_checked : box10541_12_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram51_run box10541_12_gram51_left_eq box10541_12_gram51_right_eq box10541_12_gram52_checked box10541_12_gram63_checked

private def box10541_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram50_right.bind (run row10541Orientation.signs 17 0x32102130321021303210213032104380213032104031438072602130327660737063))).map Grid.toRows)
private def box10541_12_gram68_run0 : Option (Grid 12) := box10541_12_gram68_run0Rows.map Grid.ofRows
private theorem box10541_12_gram68_run0_eq : (box10541_12_gram50_right.bind (run row10541Orientation.signs 17 0x32102130321021303210213032104380213032104031438072602130327660737063)) = box10541_12_gram68_run0 := by decide +kernel

private theorem box10541_12_gram68_run : box10541_12_gram50_right.bind (run row10541Orientation.signs 17 0x32102130321021303210213032104380213032104031438072602130327660737063) = box10541_12_gram68_run0 :=
  box10541_12_gram68_run0_eq

private def box10541_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram68_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram68_left : Option (Grid 12) := box10541_12_gram68_leftRows.map Grid.ofRows
private theorem box10541_12_gram68_left_eq : splitChild? row10541Orientation.signs box10541_12_gram68_run0 0 0 4 6 (-163089952817595) false = box10541_12_gram68_left := by decide +kernel

private def box10541_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram68_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram68_right : Option (Grid 12) := box10541_12_gram68_rightRows.map Grid.ofRows
private theorem box10541_12_gram68_right_eq : splitChild? row10541Orientation.signs box10541_12_gram68_run0 0 0 4 6 (-163089952817595) true = box10541_12_gram68_right := by decide +kernel

private def box10541_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram68_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_12_gram69_run0 : Option (Grid 12) := box10541_12_gram69_run0Rows.map Grid.ofRows
private theorem box10541_12_gram69_run0_eq : (box10541_12_gram68_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_12_gram69_run0 := by decide +kernel

private theorem box10541_12_gram69_run : box10541_12_gram68_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_12_gram69_run0 :=
  box10541_12_gram69_run0_eq

private def box10541_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram69_run0 0 0 3 4 (74721755350271) false).map Grid.toRows)
private def box10541_12_gram69_left : Option (Grid 12) := box10541_12_gram69_leftRows.map Grid.ofRows
private theorem box10541_12_gram69_left_eq : splitChild? row10541Orientation.signs box10541_12_gram69_run0 0 0 3 4 (74721755350271) false = box10541_12_gram69_left := by decide +kernel

private def box10541_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram69_run0 0 0 3 4 (74721755350271) true).map Grid.toRows)
private def box10541_12_gram69_right : Option (Grid 12) := box10541_12_gram69_rightRows.map Grid.ofRows
private theorem box10541_12_gram69_right_eq : splitChild? row10541Orientation.signs box10541_12_gram69_run0 0 0 3 4 (74721755350271) true = box10541_12_gram69_right := by decide +kernel

private def box10541_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram69_left.bind (run row10541Orientation.signs 32 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a96497647083a0736073706390629271726174306430613063a7a376976487a3607372637063a643a043804374a243807430423063a7a3874263a6438043438040838043))).map Grid.toRows)
private def box10541_12_gram70_run0 : Option (Grid 12) := box10541_12_gram70_run0Rows.map Grid.ofRows
private theorem box10541_12_gram70_run0_eq : (box10541_12_gram69_left.bind (run row10541Orientation.signs 32 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a96497647083a0736073706390629271726174306430613063a7a376976487a3607372637063a643a043804374a243807430423063a7a3874263a6438043438040838043)) = box10541_12_gram70_run0 := by decide +kernel

private def box10541_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram70_run0.bind (run row10541Orientation.signs 23 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a9649764))).map Grid.toRows)
private def box10541_12_gram70_run32 : Option (Grid 12) := box10541_12_gram70_run32Rows.map Grid.ofRows
private theorem box10541_12_gram70_run32_eq : (box10541_12_gram70_run0.bind (run row10541Orientation.signs 23 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a9649764)) = box10541_12_gram70_run32 := by decide +kernel

private theorem box10541_12_gram70_run : box10541_12_gram69_left.bind (run row10541Orientation.signs 55 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a96497647083a0736073706390629271726174306430613063a7a376976487a3607372637063a643a043804374a243807430423063a7a3874263a6438043438040838043) = box10541_12_gram70_run32 :=
  run_from_eq row10541Orientation.signs 32 23 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a96497647083a0736073706390629271726174306430613063a7a376976487a3607372637063a643a043804374a243807430423063a7a3874263a6438043438040838043 box10541_12_gram70_run0_eq (box10541_12_gram70_run32_eq)

def box10541_12_gram70 : Tree 12 := .close 55 0x429092404296908492749764726342639062743264329271726198a04380217032407430423061304296a96497647083a0736073706390629271726174306430613063a7a376976487a3607372637063a643a043804374a243807430423063a7a3874263a6438043438040838043
private theorem box10541_12_gram70_checked : box10541_12_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram69_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram70_run (by decide +kernel)

private def box10541_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram69_right.bind (run row10541Orientation.signs 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031))).map Grid.toRows)
private def box10541_12_gram71_run0 : Option (Grid 12) := box10541_12_gram71_run0Rows.map Grid.ofRows
private theorem box10541_12_gram71_run0_eq : (box10541_12_gram69_right.bind (run row10541Orientation.signs 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031)) = box10541_12_gram71_run0 := by decide +kernel

private theorem box10541_12_gram71_run : box10541_12_gram69_right.bind (run row10541Orientation.signs 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031) = box10541_12_gram71_run0 :=
  box10541_12_gram71_run0_eq

def box10541_12_gram71 : Tree 12 := .close 21 0x71909740743097207120219690847263706361439062987192719761613063a797a6a964a64381434031
private theorem box10541_12_gram71_checked : box10541_12_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram71_run (by decide +kernel)

def box10541_12_gram69 : Tree 12 := .split 1 0x6194 3 4 (74721755350271) box10541_12_gram70 box10541_12_gram71
private theorem box10541_12_gram69_checked : box10541_12_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram69_run box10541_12_gram69_left_eq box10541_12_gram69_right_eq box10541_12_gram70_checked box10541_12_gram71_checked

private theorem box10541_12_gram72_run : box10541_12_gram68_right.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram68_right :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram68_right

private def box10541_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram68_right 0 0 3 4 (74721755350271) false).map Grid.toRows)
private def box10541_12_gram72_left : Option (Grid 12) := box10541_12_gram72_leftRows.map Grid.ofRows
private theorem box10541_12_gram72_left_eq : splitChild? row10541Orientation.signs box10541_12_gram68_right 0 0 3 4 (74721755350271) false = box10541_12_gram72_left := by decide +kernel

private def box10541_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram68_right 0 0 3 4 (74721755350271) true).map Grid.toRows)
private def box10541_12_gram72_right : Option (Grid 12) := box10541_12_gram72_rightRows.map Grid.ofRows
private theorem box10541_12_gram72_right_eq : splitChild? row10541Orientation.signs box10541_12_gram68_right 0 0 3 4 (74721755350271) true = box10541_12_gram72_right := by decide +kernel

private def box10541_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram72_left.bind (run row10541Orientation.signs 26 0x72919761726161302130632061326032324021404296927172a8976487a3823187307430a3878143804382414380421040838043))).map Grid.toRows)
private def box10541_12_gram73_run0 : Option (Grid 12) := box10541_12_gram73_run0Rows.map Grid.ofRows
private theorem box10541_12_gram73_run0_eq : (box10541_12_gram72_left.bind (run row10541Orientation.signs 26 0x72919761726161302130632061326032324021404296927172a8976487a3823187307430a3878143804382414380421040838043)) = box10541_12_gram73_run0 := by decide +kernel

private theorem box10541_12_gram73_run : box10541_12_gram72_left.bind (run row10541Orientation.signs 26 0x72919761726161302130632061326032324021404296927172a8976487a3823187307430a3878143804382414380421040838043) = box10541_12_gram73_run0 :=
  box10541_12_gram73_run0_eq

def box10541_12_gram73 : Tree 12 := .close 26 0x72919761726161302130632061326032324021404296927172a8976487a3823187307430a3878143804382414380421040838043
private theorem box10541_12_gram73_checked : box10541_12_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram73_run (by decide +kernel)

private def box10541_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram72_right.bind (run row10541Orientation.signs 3 0x976474304031))).map Grid.toRows)
private def box10541_12_gram74_run0 : Option (Grid 12) := box10541_12_gram74_run0Rows.map Grid.ofRows
private theorem box10541_12_gram74_run0_eq : (box10541_12_gram72_right.bind (run row10541Orientation.signs 3 0x976474304031)) = box10541_12_gram74_run0 := by decide +kernel

private theorem box10541_12_gram74_run : box10541_12_gram72_right.bind (run row10541Orientation.signs 3 0x976474304031) = box10541_12_gram74_run0 :=
  box10541_12_gram74_run0_eq

private def box10541_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram74_run0 0 0 3 6 (185840251373117) false).map Grid.toRows)
private def box10541_12_gram74_left : Option (Grid 12) := box10541_12_gram74_leftRows.map Grid.ofRows
private theorem box10541_12_gram74_left_eq : splitChild? row10541Orientation.signs box10541_12_gram74_run0 0 0 3 6 (185840251373117) false = box10541_12_gram74_left := by decide +kernel

private def box10541_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram74_run0 0 0 3 6 (185840251373117) true).map Grid.toRows)
private def box10541_12_gram74_right : Option (Grid 12) := box10541_12_gram74_rightRows.map Grid.ofRows
private theorem box10541_12_gram74_right_eq : splitChild? row10541Orientation.signs box10541_12_gram74_run0 0 0 3 6 (185840251373117) true = box10541_12_gram74_right := by decide +kernel

private def box10541_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram74_left.bind (run row10541Orientation.signs 13 0x9740742097104296908490629271726121707430726370636130))).map Grid.toRows)
private def box10541_12_gram75_run0 : Option (Grid 12) := box10541_12_gram75_run0Rows.map Grid.ofRows
private theorem box10541_12_gram75_run0_eq : (box10541_12_gram74_left.bind (run row10541Orientation.signs 13 0x9740742097104296908490629271726121707430726370636130)) = box10541_12_gram75_run0 := by decide +kernel

private theorem box10541_12_gram75_run : box10541_12_gram74_left.bind (run row10541Orientation.signs 13 0x9740742097104296908490629271726121707430726370636130) = box10541_12_gram75_run0 :=
  box10541_12_gram75_run0_eq

def box10541_12_gram75 : Tree 12 := .close 13 0x9740742097104296908490629271726121707430726370636130
private theorem box10541_12_gram75_checked : box10541_12_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram75_run (by decide +kernel)

private def box10541_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram74_right.bind (run row10541Orientation.signs 9 0x729197617261713061302130327660737063))).map Grid.toRows)
private def box10541_12_gram76_run0 : Option (Grid 12) := box10541_12_gram76_run0Rows.map Grid.ofRows
private theorem box10541_12_gram76_run0_eq : (box10541_12_gram74_right.bind (run row10541Orientation.signs 9 0x729197617261713061302130327660737063)) = box10541_12_gram76_run0 := by decide +kernel

private theorem box10541_12_gram76_run : box10541_12_gram74_right.bind (run row10541Orientation.signs 9 0x729197617261713061302130327660737063) = box10541_12_gram76_run0 :=
  box10541_12_gram76_run0_eq

def box10541_12_gram76 : Tree 12 := .close 9 0x729197617261713061302130327660737063
private theorem box10541_12_gram76_checked : box10541_12_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram76_run (by decide +kernel)

def box10541_12_gram74 : Tree 12 := .split 3 0x976474304031 3 6 (185840251373117) box10541_12_gram75 box10541_12_gram76
private theorem box10541_12_gram74_checked : box10541_12_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram74_run box10541_12_gram74_left_eq box10541_12_gram74_right_eq box10541_12_gram75_checked box10541_12_gram76_checked

def box10541_12_gram72 : Tree 12 := .split 0 0x0 3 4 (74721755350271) box10541_12_gram73 box10541_12_gram74
private theorem box10541_12_gram72_checked : box10541_12_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram72_run box10541_12_gram72_left_eq box10541_12_gram72_right_eq box10541_12_gram73_checked box10541_12_gram74_checked

def box10541_12_gram68 : Tree 12 := .split 17 0x32102130321021303210213032104380213032104031438072602130327660737063 4 6 (-163089952817595) box10541_12_gram69 box10541_12_gram72
private theorem box10541_12_gram68_checked : box10541_12_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram68_run box10541_12_gram68_left_eq box10541_12_gram68_right_eq box10541_12_gram69_checked box10541_12_gram72_checked

def box10541_12_gram50 : Tree 12 := .split 2 0x90414031 3 6 (163089952817594) box10541_12_gram51 box10541_12_gram68
private theorem box10541_12_gram50_checked : box10541_12_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram50_run box10541_12_gram50_left_eq box10541_12_gram50_right_eq box10541_12_gram51_checked box10541_12_gram68_checked

private def box10541_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram49_right.bind (run row10541Orientation.signs 10 0x7083804343104031431040314310403143104031))).map Grid.toRows)
private def box10541_12_gram77_run0 : Option (Grid 12) := box10541_12_gram77_run0Rows.map Grid.ofRows
private theorem box10541_12_gram77_run0_eq : (box10541_12_gram49_right.bind (run row10541Orientation.signs 10 0x7083804343104031431040314310403143104031)) = box10541_12_gram77_run0 := by decide +kernel

private theorem box10541_12_gram77_run : box10541_12_gram49_right.bind (run row10541Orientation.signs 10 0x7083804343104031431040314310403143104031) = box10541_12_gram77_run0 :=
  box10541_12_gram77_run0_eq

private def box10541_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram77_run0 0 0 3 6 (163089952817594) false).map Grid.toRows)
private def box10541_12_gram77_left : Option (Grid 12) := box10541_12_gram77_leftRows.map Grid.ofRows
private theorem box10541_12_gram77_left_eq : splitChild? row10541Orientation.signs box10541_12_gram77_run0 0 0 3 6 (163089952817594) false = box10541_12_gram77_left := by decide +kernel

private def box10541_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram77_run0 0 0 3 6 (163089952817594) true).map Grid.toRows)
private def box10541_12_gram77_right : Option (Grid 12) := box10541_12_gram77_rightRows.map Grid.ofRows
private theorem box10541_12_gram77_right_eq : splitChild? row10541Orientation.signs box10541_12_gram77_run0 0 0 3 6 (163089952817594) true = box10541_12_gram77_right := by decide +kernel

private def box10541_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram77_left.bind (run row10541Orientation.signs 7 0x904174304210938472637063a043))).map Grid.toRows)
private def box10541_12_gram78_run0 : Option (Grid 12) := box10541_12_gram78_run0Rows.map Grid.ofRows
private theorem box10541_12_gram78_run0_eq : (box10541_12_gram77_left.bind (run row10541Orientation.signs 7 0x904174304210938472637063a043)) = box10541_12_gram78_run0 := by decide +kernel

private theorem box10541_12_gram78_run : box10541_12_gram77_left.bind (run row10541Orientation.signs 7 0x904174304210938472637063a043) = box10541_12_gram78_run0 :=
  box10541_12_gram78_run0_eq

private def box10541_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram78_run0 0 0 4 6 (-163089952817595) false).map Grid.toRows)
private def box10541_12_gram78_left : Option (Grid 12) := box10541_12_gram78_leftRows.map Grid.ofRows
private theorem box10541_12_gram78_left_eq : splitChild? row10541Orientation.signs box10541_12_gram78_run0 0 0 4 6 (-163089952817595) false = box10541_12_gram78_left := by decide +kernel

private def box10541_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram78_run0 0 0 4 6 (-163089952817595) true).map Grid.toRows)
private def box10541_12_gram78_right : Option (Grid 12) := box10541_12_gram78_rightRows.map Grid.ofRows
private theorem box10541_12_gram78_right_eq : splitChild? row10541Orientation.signs box10541_12_gram78_run0 0 0 4 6 (-163089952817595) true = box10541_12_gram78_right := by decide +kernel

private def box10541_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a02140213042969764726374a29062a04292714231324021304296976460737263426374a2927142313240743021307083726342633240976487a342a37496a394a9644263a643))).map Grid.toRows)
private def box10541_12_gram79_run0 : Option (Grid 12) := box10541_12_gram79_run0Rows.map Grid.ofRows
private theorem box10541_12_gram79_run0_eq : (box10541_12_gram78_left.bind (run row10541Orientation.signs 32 0x90849062927198a02140213042969764726374a29062a04292714231324021304296976460737263426374a2927142313240743021307083726342633240976487a342a37496a394a9644263a643)) = box10541_12_gram79_run0 := by decide +kernel

private def box10541_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram79_run0.bind (run row10541Orientation.signs 7 0x90849062927198a0214021304296))).map Grid.toRows)
private def box10541_12_gram79_run32 : Option (Grid 12) := box10541_12_gram79_run32Rows.map Grid.ofRows
private theorem box10541_12_gram79_run32_eq : (box10541_12_gram79_run0.bind (run row10541Orientation.signs 7 0x90849062927198a0214021304296)) = box10541_12_gram79_run32 := by decide +kernel

private theorem box10541_12_gram79_run : box10541_12_gram78_left.bind (run row10541Orientation.signs 39 0x90849062927198a02140213042969764726374a29062a04292714231324021304296976460737263426374a2927142313240743021307083726342633240976487a342a37496a394a9644263a643) = box10541_12_gram79_run32 :=
  run_from_eq row10541Orientation.signs 32 7 0x90849062927198a02140213042969764726374a29062a04292714231324021304296976460737263426374a2927142313240743021307083726342633240976487a342a37496a394a9644263a643 box10541_12_gram79_run0_eq (box10541_12_gram79_run32_eq)

def box10541_12_gram79 : Tree 12 := .close 39 0x90849062927198a02140213042969764726374a29062a04292714231324021304296976460737263426374a2927142313240743021307083726342633240976487a342a37496a394a9644263a643
private theorem box10541_12_gram79_checked : box10541_12_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram79_run (by decide +kernel)

private def box10541_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram78_right.bind (run row10541Orientation.signs 14 0xa980a94098409062a0429271423121307263324042969271a9649764))).map Grid.toRows)
private def box10541_12_gram80_run0 : Option (Grid 12) := box10541_12_gram80_run0Rows.map Grid.ofRows
private theorem box10541_12_gram80_run0_eq : (box10541_12_gram78_right.bind (run row10541Orientation.signs 14 0xa980a94098409062a0429271423121307263324042969271a9649764)) = box10541_12_gram80_run0 := by decide +kernel

private theorem box10541_12_gram80_run : box10541_12_gram78_right.bind (run row10541Orientation.signs 14 0xa980a94098409062a0429271423121307263324042969271a9649764) = box10541_12_gram80_run0 :=
  box10541_12_gram80_run0_eq

def box10541_12_gram80 : Tree 12 := .close 14 0xa980a94098409062a0429271423121307263324042969271a9649764
private theorem box10541_12_gram80_checked : box10541_12_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram80_run (by decide +kernel)

def box10541_12_gram78 : Tree 12 := .split 7 0x904174304210938472637063a043 4 6 (-163089952817595) box10541_12_gram79 box10541_12_gram80
private theorem box10541_12_gram78_checked : box10541_12_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram77_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram78_run box10541_12_gram78_left_eq box10541_12_gram78_right_eq box10541_12_gram79_checked box10541_12_gram80_checked

private def box10541_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram77_right.bind (run row10541Orientation.signs 26 0x908490629871927197616140642042969764814374a2927172614031427021707260614074306430613043104210607370634031))).map Grid.toRows)
private def box10541_12_gram81_run0 : Option (Grid 12) := box10541_12_gram81_run0Rows.map Grid.ofRows
private theorem box10541_12_gram81_run0_eq : (box10541_12_gram77_right.bind (run row10541Orientation.signs 26 0x908490629871927197616140642042969764814374a2927172614031427021707260614074306430613043104210607370634031)) = box10541_12_gram81_run0 := by decide +kernel

private theorem box10541_12_gram81_run : box10541_12_gram77_right.bind (run row10541Orientation.signs 26 0x908490629871927197616140642042969764814374a2927172614031427021707260614074306430613043104210607370634031) = box10541_12_gram81_run0 :=
  box10541_12_gram81_run0_eq

def box10541_12_gram81 : Tree 12 := .close 26 0x908490629871927197616140642042969764814374a2927172614031427021707260614074306430613043104210607370634031
private theorem box10541_12_gram81_checked : box10541_12_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram81_run (by decide +kernel)

def box10541_12_gram77 : Tree 12 := .split 10 0x7083804343104031431040314310403143104031 3 6 (163089952817594) box10541_12_gram78 box10541_12_gram81
private theorem box10541_12_gram77_checked : box10541_12_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram77_run box10541_12_gram77_left_eq box10541_12_gram77_right_eq box10541_12_gram78_checked box10541_12_gram81_checked

def box10541_12_gram49 : Tree 12 := .split 1 0x4380 3 4 (98204828934548) box10541_12_gram50 box10541_12_gram77
private theorem box10541_12_gram49_checked : box10541_12_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram49_run box10541_12_gram49_left_eq box10541_12_gram49_right_eq box10541_12_gram50_checked box10541_12_gram77_checked

private theorem box10541_12_gram82_run : box10541_12_gram48_right.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram48_right :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram48_right

private def box10541_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram48_right 0 0 3 4 (98204828934548) false).map Grid.toRows)
private def box10541_12_gram82_left : Option (Grid 12) := box10541_12_gram82_leftRows.map Grid.ofRows
private theorem box10541_12_gram82_left_eq : splitChild? row10541Orientation.signs box10541_12_gram48_right 0 0 3 4 (98204828934548) false = box10541_12_gram82_left := by decide +kernel

private def box10541_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram48_right 0 0 3 4 (98204828934548) true).map Grid.toRows)
private def box10541_12_gram82_right : Option (Grid 12) := box10541_12_gram82_rightRows.map Grid.ofRows
private theorem box10541_12_gram82_right_eq : splitChild? row10541Orientation.signs box10541_12_gram48_right 0 0 3 4 (98204828934548) true = box10541_12_gram82_right := by decide +kernel

private def box10541_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram82_left.bind (run row10541Orientation.signs 2 0x43804031))).map Grid.toRows)
private def box10541_12_gram83_run0 : Option (Grid 12) := box10541_12_gram83_run0Rows.map Grid.ofRows
private theorem box10541_12_gram83_run0_eq : (box10541_12_gram82_left.bind (run row10541Orientation.signs 2 0x43804031)) = box10541_12_gram83_run0 := by decide +kernel

private theorem box10541_12_gram83_run : box10541_12_gram82_left.bind (run row10541Orientation.signs 2 0x43804031) = box10541_12_gram83_run0 :=
  box10541_12_gram83_run0_eq

private def box10541_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram83_run0 0 0 3 6 (163089952817594) false).map Grid.toRows)
private def box10541_12_gram83_left : Option (Grid 12) := box10541_12_gram83_leftRows.map Grid.ofRows
private theorem box10541_12_gram83_left_eq : splitChild? row10541Orientation.signs box10541_12_gram83_run0 0 0 3 6 (163089952817594) false = box10541_12_gram83_left := by decide +kernel

private def box10541_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram83_run0 0 0 3 6 (163089952817594) true).map Grid.toRows)
private def box10541_12_gram83_right : Option (Grid 12) := box10541_12_gram83_rightRows.map Grid.ofRows
private theorem box10541_12_gram83_right_eq : splitChild? row10541Orientation.signs box10541_12_gram83_run0 0 0 3 6 (163089952817594) true = box10541_12_gram83_right := by decide +kernel

private theorem box10541_12_gram84_run : box10541_12_gram83_left.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram83_left :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram83_left

private def box10541_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram83_left 0 0 3 4 (74642136876197) false).map Grid.toRows)
private def box10541_12_gram84_left : Option (Grid 12) := box10541_12_gram84_leftRows.map Grid.ofRows
private theorem box10541_12_gram84_left_eq : splitChild? row10541Orientation.signs box10541_12_gram83_left 0 0 3 4 (74642136876197) false = box10541_12_gram84_left := by decide +kernel

private def box10541_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram83_left 0 0 3 4 (74642136876197) true).map Grid.toRows)
private def box10541_12_gram84_right : Option (Grid 12) := box10541_12_gram84_rightRows.map Grid.ofRows
private theorem box10541_12_gram84_right_eq : splitChild? row10541Orientation.signs box10541_12_gram83_left 0 0 3 4 (74642136876197) true = box10541_12_gram84_right := by decide +kernel

private def box10541_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram84_left.bind (run row10541Orientation.signs 4 0x6430408360434031))).map Grid.toRows)
private def box10541_12_gram85_run0 : Option (Grid 12) := box10541_12_gram85_run0Rows.map Grid.ofRows
private theorem box10541_12_gram85_run0_eq : (box10541_12_gram84_left.bind (run row10541Orientation.signs 4 0x6430408360434031)) = box10541_12_gram85_run0 := by decide +kernel

private theorem box10541_12_gram85_run : box10541_12_gram84_left.bind (run row10541Orientation.signs 4 0x6430408360434031) = box10541_12_gram85_run0 :=
  box10541_12_gram85_run0_eq

def box10541_12_gram85 : Tree 12 := .close 4 0x6430408360434031
private theorem box10541_12_gram85_checked : box10541_12_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram85_run (by decide +kernel)

private def box10541_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram84_right.bind (run row10541Orientation.signs 4 0x4063634060434031))).map Grid.toRows)
private def box10541_12_gram86_run0 : Option (Grid 12) := box10541_12_gram86_run0Rows.map Grid.ofRows
private theorem box10541_12_gram86_run0_eq : (box10541_12_gram84_right.bind (run row10541Orientation.signs 4 0x4063634060434031)) = box10541_12_gram86_run0 := by decide +kernel

private theorem box10541_12_gram86_run : box10541_12_gram84_right.bind (run row10541Orientation.signs 4 0x4063634060434031) = box10541_12_gram86_run0 :=
  box10541_12_gram86_run0_eq

def box10541_12_gram86 : Tree 12 := .close 4 0x4063634060434031
private theorem box10541_12_gram86_checked : box10541_12_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram86_run (by decide +kernel)

def box10541_12_gram84 : Tree 12 := .split 0 0x0 3 4 (74642136876197) box10541_12_gram85 box10541_12_gram86
private theorem box10541_12_gram84_checked : box10541_12_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram84_run box10541_12_gram84_left_eq box10541_12_gram84_right_eq box10541_12_gram85_checked box10541_12_gram86_checked

private def box10541_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram83_right.bind (run row10541Orientation.signs 11 0x21304210403143804031438040313276807360737063))).map Grid.toRows)
private def box10541_12_gram87_run0 : Option (Grid 12) := box10541_12_gram87_run0Rows.map Grid.ofRows
private theorem box10541_12_gram87_run0_eq : (box10541_12_gram83_right.bind (run row10541Orientation.signs 11 0x21304210403143804031438040313276807360737063)) = box10541_12_gram87_run0 := by decide +kernel

private theorem box10541_12_gram87_run : box10541_12_gram83_right.bind (run row10541Orientation.signs 11 0x21304210403143804031438040313276807360737063) = box10541_12_gram87_run0 :=
  box10541_12_gram87_run0_eq

private def box10541_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram87_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box10541_12_gram87_left : Option (Grid 12) := box10541_12_gram87_leftRows.map Grid.ofRows
private theorem box10541_12_gram87_left_eq : splitChild? row10541Orientation.signs box10541_12_gram87_run0 0 0 4 6 (-72088758595504) false = box10541_12_gram87_left := by decide +kernel

private def box10541_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram87_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box10541_12_gram87_right : Option (Grid 12) := box10541_12_gram87_rightRows.map Grid.ofRows
private theorem box10541_12_gram87_right_eq : splitChild? row10541Orientation.signs box10541_12_gram87_run0 0 0 4 6 (-72088758595504) true = box10541_12_gram87_right := by decide +kernel

private theorem box10541_12_gram88_run : box10541_12_gram87_left.bind (run row10541Orientation.signs 0 0x0) = box10541_12_gram87_left :=
  run_from_zero row10541Orientation.signs 0 box10541_12_gram87_left

private def box10541_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram87_left 0 0 3 4 (74721755350271) false).map Grid.toRows)
private def box10541_12_gram88_left : Option (Grid 12) := box10541_12_gram88_leftRows.map Grid.ofRows
private theorem box10541_12_gram88_left_eq : splitChild? row10541Orientation.signs box10541_12_gram87_left 0 0 3 4 (74721755350271) false = box10541_12_gram88_left := by decide +kernel

private def box10541_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram87_left 0 0 3 4 (74721755350271) true).map Grid.toRows)
private def box10541_12_gram88_right : Option (Grid 12) := box10541_12_gram88_rightRows.map Grid.ofRows
private theorem box10541_12_gram88_right_eq : splitChild? row10541Orientation.signs box10541_12_gram87_left 0 0 3 4 (74721755350271) true = box10541_12_gram88_right := by decide +kernel

private def box10541_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram88_left.bind (run row10541Orientation.signs 17 0x43204296327692717261217072606340613070868673604343808640408386438043))).map Grid.toRows)
private def box10541_12_gram89_run0 : Option (Grid 12) := box10541_12_gram89_run0Rows.map Grid.ofRows
private theorem box10541_12_gram89_run0_eq : (box10541_12_gram88_left.bind (run row10541Orientation.signs 17 0x43204296327692717261217072606340613070868673604343808640408386438043)) = box10541_12_gram89_run0 := by decide +kernel

private theorem box10541_12_gram89_run : box10541_12_gram88_left.bind (run row10541Orientation.signs 17 0x43204296327692717261217072606340613070868673604343808640408386438043) = box10541_12_gram89_run0 :=
  box10541_12_gram89_run0_eq

def box10541_12_gram89 : Tree 12 := .close 17 0x43204296327692717261217072606340613070868673604343808640408386438043
private theorem box10541_12_gram89_checked : box10541_12_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram89_run (by decide +kernel)

private def box10541_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram88_right.bind (run row10541Orientation.signs 4 0x9764743042104031))).map Grid.toRows)
private def box10541_12_gram90_run0 : Option (Grid 12) := box10541_12_gram90_run0Rows.map Grid.ofRows
private theorem box10541_12_gram90_run0_eq : (box10541_12_gram88_right.bind (run row10541Orientation.signs 4 0x9764743042104031)) = box10541_12_gram90_run0 := by decide +kernel

private theorem box10541_12_gram90_run : box10541_12_gram88_right.bind (run row10541Orientation.signs 4 0x9764743042104031) = box10541_12_gram90_run0 :=
  box10541_12_gram90_run0_eq

private def box10541_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram90_run0 0 0 3 6 (185840251373117) false).map Grid.toRows)
private def box10541_12_gram90_left : Option (Grid 12) := box10541_12_gram90_leftRows.map Grid.ofRows
private theorem box10541_12_gram90_left_eq : splitChild? row10541Orientation.signs box10541_12_gram90_run0 0 0 3 6 (185840251373117) false = box10541_12_gram90_left := by decide +kernel

private def box10541_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram90_run0 0 0 3 6 (185840251373117) true).map Grid.toRows)
private def box10541_12_gram90_right : Option (Grid 12) := box10541_12_gram90_rightRows.map Grid.ofRows
private theorem box10541_12_gram90_right_eq : splitChild? row10541Orientation.signs box10541_12_gram90_run0 0 0 3 6 (185840251373117) true = box10541_12_gram90_right := by decide +kernel

private def box10541_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram90_left.bind (run row10541Orientation.signs 8 0x72919761726121707260613070636043))).map Grid.toRows)
private def box10541_12_gram91_run0 : Option (Grid 12) := box10541_12_gram91_run0Rows.map Grid.ofRows
private theorem box10541_12_gram91_run0_eq : (box10541_12_gram90_left.bind (run row10541Orientation.signs 8 0x72919761726121707260613070636043)) = box10541_12_gram91_run0 := by decide +kernel

private theorem box10541_12_gram91_run : box10541_12_gram90_left.bind (run row10541Orientation.signs 8 0x72919761726121707260613070636043) = box10541_12_gram91_run0 :=
  box10541_12_gram91_run0_eq

def box10541_12_gram91 : Tree 12 := .close 8 0x72919761726121707260613070636043
private theorem box10541_12_gram91_checked : box10541_12_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram91_run (by decide +kernel)

private def box10541_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram90_right.bind (run row10541Orientation.signs 15 0x709490749764706474a29062927197217260743042302130327660737063))).map Grid.toRows)
private def box10541_12_gram92_run0 : Option (Grid 12) := box10541_12_gram92_run0Rows.map Grid.ofRows
private theorem box10541_12_gram92_run0_eq : (box10541_12_gram90_right.bind (run row10541Orientation.signs 15 0x709490749764706474a29062927197217260743042302130327660737063)) = box10541_12_gram92_run0 := by decide +kernel

private theorem box10541_12_gram92_run : box10541_12_gram90_right.bind (run row10541Orientation.signs 15 0x709490749764706474a29062927197217260743042302130327660737063) = box10541_12_gram92_run0 :=
  box10541_12_gram92_run0_eq

def box10541_12_gram92 : Tree 12 := .close 15 0x709490749764706474a29062927197217260743042302130327660737063
private theorem box10541_12_gram92_checked : box10541_12_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram92_run (by decide +kernel)

def box10541_12_gram90 : Tree 12 := .split 4 0x9764743042104031 3 6 (185840251373117) box10541_12_gram91 box10541_12_gram92
private theorem box10541_12_gram90_checked : box10541_12_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram90_run box10541_12_gram90_left_eq box10541_12_gram90_right_eq box10541_12_gram91_checked box10541_12_gram92_checked

def box10541_12_gram88 : Tree 12 := .split 0 0x0 3 4 (74721755350271) box10541_12_gram89 box10541_12_gram90
private theorem box10541_12_gram88_checked : box10541_12_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram88_run box10541_12_gram88_left_eq box10541_12_gram88_right_eq box10541_12_gram89_checked box10541_12_gram90_checked

private def box10541_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram87_right.bind (run row10541Orientation.signs 11 0x60434031438063404320427632766043726063406043))).map Grid.toRows)
private def box10541_12_gram93_run0 : Option (Grid 12) := box10541_12_gram93_run0Rows.map Grid.ofRows
private theorem box10541_12_gram93_run0_eq : (box10541_12_gram87_right.bind (run row10541Orientation.signs 11 0x60434031438063404320427632766043726063406043)) = box10541_12_gram93_run0 := by decide +kernel

private theorem box10541_12_gram93_run : box10541_12_gram87_right.bind (run row10541Orientation.signs 11 0x60434031438063404320427632766043726063406043) = box10541_12_gram93_run0 :=
  box10541_12_gram93_run0_eq

def box10541_12_gram93 : Tree 12 := .close 11 0x60434031438063404320427632766043726063406043
private theorem box10541_12_gram93_checked : box10541_12_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram93_run (by decide +kernel)

def box10541_12_gram87 : Tree 12 := .split 11 0x21304210403143804031438040313276807360737063 4 6 (-72088758595504) box10541_12_gram88 box10541_12_gram93
private theorem box10541_12_gram87_checked : box10541_12_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram87_run box10541_12_gram87_left_eq box10541_12_gram87_right_eq box10541_12_gram88_checked box10541_12_gram93_checked

def box10541_12_gram83 : Tree 12 := .split 2 0x43804031 3 6 (163089952817594) box10541_12_gram84 box10541_12_gram87
private theorem box10541_12_gram83_checked : box10541_12_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box10541_12_gram83_run box10541_12_gram83_left_eq box10541_12_gram83_right_eq box10541_12_gram84_checked box10541_12_gram87_checked

private def box10541_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram82_right.bind (run row10541Orientation.signs 16 0x6073403143107083804340314310403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_12_gram94_run0 : Option (Grid 12) := box10541_12_gram94_run0Rows.map Grid.ofRows
private theorem box10541_12_gram94_run0_eq : (box10541_12_gram82_right.bind (run row10541Orientation.signs 16 0x6073403143107083804340314310403143104031431040314310403143104031)) = box10541_12_gram94_run0 := by decide +kernel

private theorem box10541_12_gram94_run : box10541_12_gram82_right.bind (run row10541Orientation.signs 16 0x6073403143107083804340314310403143104031431040314310403143104031) = box10541_12_gram94_run0 :=
  box10541_12_gram94_run0_eq

private def box10541_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram94_run0 0 0 3 6 (163089952817594) false).map Grid.toRows)
private def box10541_12_gram94_left : Option (Grid 12) := box10541_12_gram94_leftRows.map Grid.ofRows
private theorem box10541_12_gram94_left_eq : splitChild? row10541Orientation.signs box10541_12_gram94_run0 0 0 3 6 (163089952817594) false = box10541_12_gram94_left := by decide +kernel

private def box10541_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_12_gram94_run0 0 0 3 6 (163089952817594) true).map Grid.toRows)
private def box10541_12_gram94_right : Option (Grid 12) := box10541_12_gram94_rightRows.map Grid.ofRows
private theorem box10541_12_gram94_right_eq : splitChild? row10541Orientation.signs box10541_12_gram94_run0 0 0 3 6 (163089952817594) true = box10541_12_gram94_right := by decide +kernel

private def box10541_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram94_left.bind (run row10541Orientation.signs 6 0x643043106043403164304310))).map Grid.toRows)
private def box10541_12_gram95_run0 : Option (Grid 12) := box10541_12_gram95_run0Rows.map Grid.ofRows
private theorem box10541_12_gram95_run0_eq : (box10541_12_gram94_left.bind (run row10541Orientation.signs 6 0x643043106043403164304310)) = box10541_12_gram95_run0 := by decide +kernel

private theorem box10541_12_gram95_run : box10541_12_gram94_left.bind (run row10541Orientation.signs 6 0x643043106043403164304310) = box10541_12_gram95_run0 :=
  box10541_12_gram95_run0_eq

def box10541_12_gram95 : Tree 12 := .close 6 0x643043106043403164304310
private theorem box10541_12_gram95_checked : box10541_12_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box10541_12_gram95_run (by decide +kernel)

private def box10541_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_12_gram94_right.bind (run row10541Orientation.signs 14 0x743074204296706474a2927142702170726074306430421060737063))).map Grid.toRows)
private def box10541_12_gram96_run0 : Option (Grid 12) := box10541_12_gram96_run0Rows.map Grid.ofRows
private theorem box10541_12_gram96_run0_eq : (box10541_12_gram94_right.bind (run row10541Orientation.signs 14 0x743074204296706474a2927142702170726074306430421060737063)) = box10541_12_gram96_run0 := by decide +kernel

private theorem box10541_12_gram96_run : box10541_12_gram94_right.bind (run row10541Orientation.signs 14 0x743074204296706474a2927142702170726074306430421060737063) = box10541_12_gram96_run0 :=
  box10541_12_gram96_run0_eq

def box10541_12_gram96 : Tree 12 := .close 14 0x743074204296706474a2927142702170726074306430421060737063
private theorem box10541_12_gram96_checked : box10541_12_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box10541_12_gram96_run (by decide +kernel)

def box10541_12_gram94 : Tree 12 := .split 16 0x6073403143107083804340314310403143104031431040314310403143104031 3 6 (163089952817594) box10541_12_gram95 box10541_12_gram96
private theorem box10541_12_gram94_checked : box10541_12_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram82_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram94_run box10541_12_gram94_left_eq box10541_12_gram94_right_eq box10541_12_gram95_checked box10541_12_gram96_checked

def box10541_12_gram82 : Tree 12 := .split 0 0x0 3 4 (98204828934548) box10541_12_gram83 box10541_12_gram94
private theorem box10541_12_gram82_checked : box10541_12_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram82_run box10541_12_gram82_left_eq box10541_12_gram82_right_eq box10541_12_gram83_checked box10541_12_gram94_checked

def box10541_12_gram48 : Tree 12 := .split 1 0x6073 4 6 (-117589355706549) box10541_12_gram49 box10541_12_gram82
theorem box10541_12_gram48_checked : box10541_12_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_12_gram48_run box10541_12_gram48_left_eq box10541_12_gram48_right_eq box10541_12_gram49_checked box10541_12_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
