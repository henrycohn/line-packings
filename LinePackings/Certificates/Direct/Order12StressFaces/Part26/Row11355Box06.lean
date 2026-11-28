module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11355_6_start : Option (Grid 12) := box11355_6_startRows.map Grid.ofRows
private theorem box11355_6_start_eq : (some (angleStart row11355Pattern row11355Cuts (206004498580110, 206373934487043))) = box11355_6_start := by decide +kernel

private def box11355_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361))).map Grid.toRows)
private def box11355_6_gram0_run0 : Option (Grid 12) := box11355_6_gram0_run0Rows.map Grid.ofRows
private theorem box11355_6_gram0_run0_eq : (box11355_6_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361)) = box11355_6_gram0_run0 := by decide +kernel

private theorem box11355_6_gram0_run : box11355_6_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361) = box11355_6_gram0_run0 :=
  box11355_6_gram0_run0_eq

private def box11355_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram0_run0 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11355_6_gram0_left : Option (Grid 12) := box11355_6_gram0_leftRows.map Grid.ofRows
private theorem box11355_6_gram0_left_eq : splitChild? row11355Orientation.signs box11355_6_gram0_run0 0 0 3 4 (101688156262597) false = box11355_6_gram0_left := by decide +kernel

private def box11355_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram0_run0 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11355_6_gram0_right : Option (Grid 12) := box11355_6_gram0_rightRows.map Grid.ofRows
private theorem box11355_6_gram0_right_eq : splitChild? row11355Orientation.signs box11355_6_gram0_run0 0 0 3 4 (101688156262597) true = box11355_6_gram0_right := by decide +kernel

private def box11355_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram0_left.bind (run row11355Orientation.signs 7 0xa1b4b376b17676a1a1b4b1766341))).map Grid.toRows)
private def box11355_6_gram1_run0 : Option (Grid 12) := box11355_6_gram1_run0Rows.map Grid.ofRows
private theorem box11355_6_gram1_run0_eq : (box11355_6_gram0_left.bind (run row11355Orientation.signs 7 0xa1b4b376b17676a1a1b4b1766341)) = box11355_6_gram1_run0 := by decide +kernel

private theorem box11355_6_gram1_run : box11355_6_gram0_left.bind (run row11355Orientation.signs 7 0xa1b4b376b17676a1a1b4b1766341) = box11355_6_gram1_run0 :=
  box11355_6_gram1_run0_eq

private def box11355_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram1_run0 0 0 3 10 (-97395306926374) false).map Grid.toRows)
private def box11355_6_gram1_left : Option (Grid 12) := box11355_6_gram1_leftRows.map Grid.ofRows
private theorem box11355_6_gram1_left_eq : splitChild? row11355Orientation.signs box11355_6_gram1_run0 0 0 3 10 (-97395306926374) false = box11355_6_gram1_left := by decide +kernel

private def box11355_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram1_run0 0 0 3 10 (-97395306926374) true).map Grid.toRows)
private def box11355_6_gram1_right : Option (Grid 12) := box11355_6_gram1_rightRows.map Grid.ofRows
private theorem box11355_6_gram1_right_eq : splitChild? row11355Orientation.signs box11355_6_gram1_run0 0 0 3 10 (-97395306926374) true = box11355_6_gram1_right := by decide +kernel

private def box11355_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7))).map Grid.toRows)
private def box11355_6_gram2_run0 : Option (Grid 12) := box11355_6_gram2_run0Rows.map Grid.ofRows
private theorem box11355_6_gram2_run0_eq : (box11355_6_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7)) = box11355_6_gram2_run0 := by decide +kernel

private theorem box11355_6_gram2_run : box11355_6_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7) = box11355_6_gram2_run0 :=
  box11355_6_gram2_run0_eq

private def box11355_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram2_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11355_6_gram2_left : Option (Grid 12) := box11355_6_gram2_leftRows.map Grid.ofRows
private theorem box11355_6_gram2_left_eq : splitChild? row11355Orientation.signs box11355_6_gram2_run0 0 0 3 4 (60876132174287) false = box11355_6_gram2_left := by decide +kernel

private def box11355_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram2_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11355_6_gram2_right : Option (Grid 12) := box11355_6_gram2_rightRows.map Grid.ofRows
private theorem box11355_6_gram2_right_eq : splitChild? row11355Orientation.signs box11355_6_gram2_run0 0 0 3 4 (60876132174287) true = box11355_6_gram2_right := by decide +kernel

private def box11355_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram2_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_6_gram3_run0 : Option (Grid 12) := box11355_6_gram3_run0Rows.map Grid.ofRows
private theorem box11355_6_gram3_run0_eq : (box11355_6_gram2_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_6_gram3_run0 := by decide +kernel

private theorem box11355_6_gram3_run : box11355_6_gram2_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_6_gram3_run0 :=
  box11355_6_gram3_run0_eq

private def box11355_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram3_run0 0 0 3 10 (-136060906346572) false).map Grid.toRows)
private def box11355_6_gram3_left : Option (Grid 12) := box11355_6_gram3_leftRows.map Grid.ofRows
private theorem box11355_6_gram3_left_eq : splitChild? row11355Orientation.signs box11355_6_gram3_run0 0 0 3 10 (-136060906346572) false = box11355_6_gram3_left := by decide +kernel

private def box11355_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram3_run0 0 0 3 10 (-136060906346572) true).map Grid.toRows)
private def box11355_6_gram3_right : Option (Grid 12) := box11355_6_gram3_rightRows.map Grid.ofRows
private theorem box11355_6_gram3_right_eq : splitChild? row11355Orientation.signs box11355_6_gram3_run0 0 0 3 10 (-136060906346572) true = box11355_6_gram3_right := by decide +kernel

private def box11355_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram3_left.bind (run row11355Orientation.signs 11 0xa197978397a193b663b4a1b4b6a487b3ba73b3a7ba73))).map Grid.toRows)
private def box11355_6_gram4_run0 : Option (Grid 12) := box11355_6_gram4_run0Rows.map Grid.ofRows
private theorem box11355_6_gram4_run0_eq : (box11355_6_gram3_left.bind (run row11355Orientation.signs 11 0xa197978397a193b663b4a1b4b6a487b3ba73b3a7ba73)) = box11355_6_gram4_run0 := by decide +kernel

private theorem box11355_6_gram4_run : box11355_6_gram3_left.bind (run row11355Orientation.signs 11 0xa197978397a193b663b4a1b4b6a487b3ba73b3a7ba73) = box11355_6_gram4_run0 :=
  box11355_6_gram4_run0_eq

def box11355_6_gram4 : Tree 12 := .close 11 0xa197978397a193b663b4a1b4b6a487b3ba73b3a7ba73
private theorem box11355_6_gram4_checked : box11355_6_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_6_gram4_run (by decide +kernel)

private def box11355_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram3_right.bind (run row11355Orientation.signs 1 0xa873))).map Grid.toRows)
private def box11355_6_gram5_run0 : Option (Grid 12) := box11355_6_gram5_run0Rows.map Grid.ofRows
private theorem box11355_6_gram5_run0_eq : (box11355_6_gram3_right.bind (run row11355Orientation.signs 1 0xa873)) = box11355_6_gram5_run0 := by decide +kernel

private theorem box11355_6_gram5_run : box11355_6_gram3_right.bind (run row11355Orientation.signs 1 0xa873) = box11355_6_gram5_run0 :=
  box11355_6_gram5_run0_eq

private def box11355_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram5_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11355_6_gram5_left : Option (Grid 12) := box11355_6_gram5_leftRows.map Grid.ofRows
private theorem box11355_6_gram5_left_eq : splitChild? row11355Orientation.signs box11355_6_gram5_run0 0 0 3 4 (40470120130132) false = box11355_6_gram5_left := by decide +kernel

private def box11355_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram5_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11355_6_gram5_right : Option (Grid 12) := box11355_6_gram5_rightRows.map Grid.ofRows
private theorem box11355_6_gram5_right_eq : splitChild? row11355Orientation.signs box11355_6_gram5_run0 0 0 3 4 (40470120130132) true = box11355_6_gram5_right := by decide +kernel

private def box11355_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341))).map Grid.toRows)
private def box11355_6_gram6_run0 : Option (Grid 12) := box11355_6_gram6_run0Rows.map Grid.ofRows
private theorem box11355_6_gram6_run0_eq : (box11355_6_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341)) = box11355_6_gram6_run0 := by decide +kernel

private theorem box11355_6_gram6_run : box11355_6_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341) = box11355_6_gram6_run0 :=
  box11355_6_gram6_run0_eq

def box11355_6_gram6 : Tree 12 := .close 2 0xa6436341
private theorem box11355_6_gram6_checked : box11355_6_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_6_gram6_run (by decide +kernel)

private def box11355_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram5_right.bind (run row11355Orientation.signs 9 0x91839143938181a993b663b4a1b4b1438143))).map Grid.toRows)
private def box11355_6_gram7_run0 : Option (Grid 12) := box11355_6_gram7_run0Rows.map Grid.ofRows
private theorem box11355_6_gram7_run0_eq : (box11355_6_gram5_right.bind (run row11355Orientation.signs 9 0x91839143938181a993b663b4a1b4b1438143)) = box11355_6_gram7_run0 := by decide +kernel

private theorem box11355_6_gram7_run : box11355_6_gram5_right.bind (run row11355Orientation.signs 9 0x91839143938181a993b663b4a1b4b1438143) = box11355_6_gram7_run0 :=
  box11355_6_gram7_run0_eq

def box11355_6_gram7 : Tree 12 := .close 9 0x91839143938181a993b663b4a1b4b1438143
private theorem box11355_6_gram7_checked : box11355_6_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_6_gram7_run (by decide +kernel)

def box11355_6_gram5 : Tree 12 := .split 1 0xa873 3 4 (40470120130132) box11355_6_gram6 box11355_6_gram7
private theorem box11355_6_gram5_checked : box11355_6_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_6_gram5_run box11355_6_gram5_left_eq box11355_6_gram5_right_eq box11355_6_gram6_checked box11355_6_gram7_checked

def box11355_6_gram3 : Tree 12 := .split 1 0x6341 3 10 (-136060906346572) box11355_6_gram4 box11355_6_gram5
private theorem box11355_6_gram3_checked : box11355_6_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_6_gram3_run box11355_6_gram3_left_eq box11355_6_gram3_right_eq box11355_6_gram4_checked box11355_6_gram5_checked

private def box11355_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram2_right.bind (run row11355Orientation.signs 23 0xa197978397a1876191a78694814397a1849090b684969783867360326031324093b663b46394b043b04190414031))).map Grid.toRows)
private def box11355_6_gram8_run0 : Option (Grid 12) := box11355_6_gram8_run0Rows.map Grid.ofRows
private theorem box11355_6_gram8_run0_eq : (box11355_6_gram2_right.bind (run row11355Orientation.signs 23 0xa197978397a1876191a78694814397a1849090b684969783867360326031324093b663b46394b043b04190414031)) = box11355_6_gram8_run0 := by decide +kernel

private theorem box11355_6_gram8_run : box11355_6_gram2_right.bind (run row11355Orientation.signs 23 0xa197978397a1876191a78694814397a1849090b684969783867360326031324093b663b46394b043b04190414031) = box11355_6_gram8_run0 :=
  box11355_6_gram8_run0_eq

def box11355_6_gram8 : Tree 12 := .close 23 0xa197978397a1876191a78694814397a1849090b684969783867360326031324093b663b46394b043b04190414031
private theorem box11355_6_gram8_checked : box11355_6_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_6_gram8_run (by decide +kernel)

def box11355_6_gram2 : Tree 12 := .split 2 0x87b3b3a7 3 4 (60876132174287) box11355_6_gram3 box11355_6_gram8
private theorem box11355_6_gram2_checked : box11355_6_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_6_gram2_run box11355_6_gram2_left_eq box11355_6_gram2_right_eq box11355_6_gram3_checked box11355_6_gram8_checked

private def box11355_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram1_right.bind (run row11355Orientation.signs 3 0x63a993a193ba))).map Grid.toRows)
private def box11355_6_gram9_run0 : Option (Grid 12) := box11355_6_gram9_run0Rows.map Grid.ofRows
private theorem box11355_6_gram9_run0_eq : (box11355_6_gram1_right.bind (run row11355Orientation.signs 3 0x63a993a193ba)) = box11355_6_gram9_run0 := by decide +kernel

private theorem box11355_6_gram9_run : box11355_6_gram1_right.bind (run row11355Orientation.signs 3 0x63a993a193ba) = box11355_6_gram9_run0 :=
  box11355_6_gram9_run0_eq

private def box11355_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram9_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11355_6_gram9_left : Option (Grid 12) := box11355_6_gram9_leftRows.map Grid.ofRows
private theorem box11355_6_gram9_left_eq : splitChild? row11355Orientation.signs box11355_6_gram9_run0 0 0 3 4 (60876132174287) false = box11355_6_gram9_left := by decide +kernel

private def box11355_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_6_gram9_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11355_6_gram9_right : Option (Grid 12) := box11355_6_gram9_rightRows.map Grid.ofRows
private theorem box11355_6_gram9_right_eq : splitChild? row11355Orientation.signs box11355_6_gram9_run0 0 0 3 4 (60876132174287) true = box11355_6_gram9_right := by decide +kernel

private def box11355_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram9_left.bind (run row11355Orientation.signs 2 0xa6436341))).map Grid.toRows)
private def box11355_6_gram10_run0 : Option (Grid 12) := box11355_6_gram10_run0Rows.map Grid.ofRows
private theorem box11355_6_gram10_run0_eq : (box11355_6_gram9_left.bind (run row11355Orientation.signs 2 0xa6436341)) = box11355_6_gram10_run0 := by decide +kernel

private theorem box11355_6_gram10_run : box11355_6_gram9_left.bind (run row11355Orientation.signs 2 0xa6436341) = box11355_6_gram10_run0 :=
  box11355_6_gram10_run0_eq

def box11355_6_gram10 : Tree 12 := .close 2 0xa6436341
private theorem box11355_6_gram10_checked : box11355_6_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11355_6_gram10_run (by decide +kernel)

private def box11355_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram9_right.bind (run row11355Orientation.signs 19 0xba94b9a3ba63a342a261a23163212130b3769364a263216363a13240a3b9b37663b463944031))).map Grid.toRows)
private def box11355_6_gram11_run0 : Option (Grid 12) := box11355_6_gram11_run0Rows.map Grid.ofRows
private theorem box11355_6_gram11_run0_eq : (box11355_6_gram9_right.bind (run row11355Orientation.signs 19 0xba94b9a3ba63a342a261a23163212130b3769364a263216363a13240a3b9b37663b463944031)) = box11355_6_gram11_run0 := by decide +kernel

private theorem box11355_6_gram11_run : box11355_6_gram9_right.bind (run row11355Orientation.signs 19 0xba94b9a3ba63a342a261a23163212130b3769364a263216363a13240a3b9b37663b463944031) = box11355_6_gram11_run0 :=
  box11355_6_gram11_run0_eq

def box11355_6_gram11 : Tree 12 := .close 19 0xba94b9a3ba63a342a261a23163212130b3769364a263216363a13240a3b9b37663b463944031
private theorem box11355_6_gram11_checked : box11355_6_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11355_6_gram11_run (by decide +kernel)

def box11355_6_gram9 : Tree 12 := .split 3 0x63a993a193ba 3 4 (60876132174287) box11355_6_gram10 box11355_6_gram11
private theorem box11355_6_gram9_checked : box11355_6_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_6_gram9_run box11355_6_gram9_left_eq box11355_6_gram9_right_eq box11355_6_gram10_checked box11355_6_gram11_checked

def box11355_6_gram1 : Tree 12 := .split 7 0xa1b4b376b17676a1a1b4b1766341 3 10 (-97395306926374) box11355_6_gram2 box11355_6_gram9
private theorem box11355_6_gram1_checked : box11355_6_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_6_gram1_run box11355_6_gram1_left_eq box11355_6_gram1_right_eq box11355_6_gram2_checked box11355_6_gram9_checked

private def box11355_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_6_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_6_gram12_run0 : Option (Grid 12) := box11355_6_gram12_run0Rows.map Grid.ofRows
private theorem box11355_6_gram12_run0_eq : (box11355_6_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_6_gram12_run0 := by decide +kernel

private theorem box11355_6_gram12_run : box11355_6_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_6_gram12_run0 :=
  box11355_6_gram12_run0_eq

def box11355_6_gram12 : Tree 12 := .close 1 0x3041
private theorem box11355_6_gram12_checked : box11355_6_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_6_gram12_run (by decide +kernel)

def box11355_6_gram0 : Tree 12 := .split 5 0xa3b797a663b476a1b361 3 4 (101688156262597) box11355_6_gram1 box11355_6_gram12
private theorem box11355_6_gram0_checked : box11355_6_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_6_start = true :=
  Tree.checkToFrom_split_eq box11355_6_gram0_run box11355_6_gram0_left_eq box11355_6_gram0_right_eq box11355_6_gram1_checked box11355_6_gram12_checked

def box11355_6 : CoherenceTree 12 := .box box11355_6_gram0

theorem box11355_6_checked : box11355_6.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11355_6_gram0)
    box11355_6_start_eq box11355_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
