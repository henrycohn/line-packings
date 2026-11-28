module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11355_9_start : Option (Grid 12) := box11355_9_startRows.map Grid.ofRows
private theorem box11355_9_start_eq : (some (angleStart row11355Pattern row11355Cuts (207112806300908, 207482242207841))) = box11355_9_start := by decide +kernel

private def box11355_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_start.bind (run row11355Orientation.signs 4 0xa3b797a663b476a1))).map Grid.toRows)
private def box11355_9_gram0_run0 : Option (Grid 12) := box11355_9_gram0_run0Rows.map Grid.ofRows
private theorem box11355_9_gram0_run0_eq : (box11355_9_start.bind (run row11355Orientation.signs 4 0xa3b797a663b476a1)) = box11355_9_gram0_run0 := by decide +kernel

private theorem box11355_9_gram0_run : box11355_9_start.bind (run row11355Orientation.signs 4 0xa3b797a663b476a1) = box11355_9_gram0_run0 :=
  box11355_9_gram0_run0_eq

private def box11355_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram0_run0 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11355_9_gram0_left : Option (Grid 12) := box11355_9_gram0_leftRows.map Grid.ofRows
private theorem box11355_9_gram0_left_eq : splitChild? row11355Orientation.signs box11355_9_gram0_run0 0 0 3 4 (103172542534525) false = box11355_9_gram0_left := by decide +kernel

private def box11355_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram0_run0 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11355_9_gram0_right : Option (Grid 12) := box11355_9_gram0_rightRows.map Grid.ofRows
private theorem box11355_9_gram0_right_eq : splitChild? row11355Orientation.signs box11355_9_gram0_run0 0 0 3 4 (103172542534525) true = box11355_9_gram0_right := by decide +kernel

private def box11355_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram0_left.bind (run row11355Orientation.signs 2 0xa1b4b176))).map Grid.toRows)
private def box11355_9_gram1_run0 : Option (Grid 12) := box11355_9_gram1_run0Rows.map Grid.ofRows
private theorem box11355_9_gram1_run0_eq : (box11355_9_gram0_left.bind (run row11355Orientation.signs 2 0xa1b4b176)) = box11355_9_gram1_run0 := by decide +kernel

private theorem box11355_9_gram1_run : box11355_9_gram0_left.bind (run row11355Orientation.signs 2 0xa1b4b176) = box11355_9_gram1_run0 :=
  box11355_9_gram1_run0_eq

private def box11355_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram1_run0 0 0 3 10 (-100068088020681) false).map Grid.toRows)
private def box11355_9_gram1_left : Option (Grid 12) := box11355_9_gram1_leftRows.map Grid.ofRows
private theorem box11355_9_gram1_left_eq : splitChild? row11355Orientation.signs box11355_9_gram1_run0 0 0 3 10 (-100068088020681) false = box11355_9_gram1_left := by decide +kernel

private def box11355_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram1_run0 0 0 3 10 (-100068088020681) true).map Grid.toRows)
private def box11355_9_gram1_right : Option (Grid 12) := box11355_9_gram1_rightRows.map Grid.ofRows
private theorem box11355_9_gram1_right_eq : splitChild? row11355Orientation.signs box11355_9_gram1_run0 0 0 3 10 (-100068088020681) true = box11355_9_gram1_right := by decide +kernel

private def box11355_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram1_left.bind (run row11355Orientation.signs 6 0xa1b4b3a763a7b17697a176a1))).map Grid.toRows)
private def box11355_9_gram2_run0 : Option (Grid 12) := box11355_9_gram2_run0Rows.map Grid.ofRows
private theorem box11355_9_gram2_run0_eq : (box11355_9_gram1_left.bind (run row11355Orientation.signs 6 0xa1b4b3a763a7b17697a176a1)) = box11355_9_gram2_run0 := by decide +kernel

private theorem box11355_9_gram2_run : box11355_9_gram1_left.bind (run row11355Orientation.signs 6 0xa1b4b3a763a7b17697a176a1) = box11355_9_gram2_run0 :=
  box11355_9_gram2_run0_eq

private def box11355_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram2_run0 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11355_9_gram2_left : Option (Grid 12) := box11355_9_gram2_leftRows.map Grid.ofRows
private theorem box11355_9_gram2_left_eq : splitChild? row11355Orientation.signs box11355_9_gram2_run0 0 0 3 4 (63244974698219) false = box11355_9_gram2_left := by decide +kernel

private def box11355_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram2_run0 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11355_9_gram2_right : Option (Grid 12) := box11355_9_gram2_rightRows.map Grid.ofRows
private theorem box11355_9_gram2_right_eq : splitChild? row11355Orientation.signs box11355_9_gram2_run0 0 0 3 4 (63244974698219) true = box11355_9_gram2_right := by decide +kernel

private def box11355_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram2_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_9_gram3_run0 : Option (Grid 12) := box11355_9_gram3_run0Rows.map Grid.ofRows
private theorem box11355_9_gram3_run0_eq : (box11355_9_gram2_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_9_gram3_run0 := by decide +kernel

private theorem box11355_9_gram3_run : box11355_9_gram2_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_9_gram3_run0 :=
  box11355_9_gram3_run0_eq

private def box11355_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram3_run0 0 0 3 10 (-138443428600065) false).map Grid.toRows)
private def box11355_9_gram3_left : Option (Grid 12) := box11355_9_gram3_leftRows.map Grid.ofRows
private theorem box11355_9_gram3_left_eq : splitChild? row11355Orientation.signs box11355_9_gram3_run0 0 0 3 10 (-138443428600065) false = box11355_9_gram3_left := by decide +kernel

private def box11355_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram3_run0 0 0 3 10 (-138443428600065) true).map Grid.toRows)
private def box11355_9_gram3_right : Option (Grid 12) := box11355_9_gram3_rightRows.map Grid.ofRows
private theorem box11355_9_gram3_right_eq : splitChild? row11355Orientation.signs box11355_9_gram3_run0 0 0 3 10 (-138443428600065) true = box11355_9_gram3_right := by decide +kernel

private def box11355_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram3_left.bind (run row11355Orientation.signs 11 0xa197a1b4978393b663b4b6a487b3ba73b3a763a7ba73))).map Grid.toRows)
private def box11355_9_gram4_run0 : Option (Grid 12) := box11355_9_gram4_run0Rows.map Grid.ofRows
private theorem box11355_9_gram4_run0_eq : (box11355_9_gram3_left.bind (run row11355Orientation.signs 11 0xa197a1b4978393b663b4b6a487b3ba73b3a763a7ba73)) = box11355_9_gram4_run0 := by decide +kernel

private theorem box11355_9_gram4_run : box11355_9_gram3_left.bind (run row11355Orientation.signs 11 0xa197a1b4978393b663b4b6a487b3ba73b3a763a7ba73) = box11355_9_gram4_run0 :=
  box11355_9_gram4_run0_eq

def box11355_9_gram4 : Tree 12 := .close 11 0xa197a1b4978393b663b4b6a487b3ba73b3a763a7ba73
private theorem box11355_9_gram4_checked : box11355_9_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_9_gram4_run (by decide +kernel)

private def box11355_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram3_right.bind (run row11355Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box11355_9_gram5_run0 : Option (Grid 12) := box11355_9_gram5_run0Rows.map Grid.ofRows
private theorem box11355_9_gram5_run0_eq : (box11355_9_gram3_right.bind (run row11355Orientation.signs 1 0x87b3)) = box11355_9_gram5_run0 := by decide +kernel

private theorem box11355_9_gram5_run : box11355_9_gram3_right.bind (run row11355Orientation.signs 1 0x87b3) = box11355_9_gram5_run0 :=
  box11355_9_gram5_run0_eq

private def box11355_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram5_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11355_9_gram5_left : Option (Grid 12) := box11355_9_gram5_leftRows.map Grid.ofRows
private theorem box11355_9_gram5_left_eq : splitChild? row11355Orientation.signs box11355_9_gram5_run0 0 0 3 4 (43281190780066) false = box11355_9_gram5_left := by decide +kernel

private def box11355_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram5_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11355_9_gram5_right : Option (Grid 12) := box11355_9_gram5_rightRows.map Grid.ofRows
private theorem box11355_9_gram5_right_eq : splitChild? row11355Orientation.signs box11355_9_gram5_run0 0 0 3 4 (43281190780066) true = box11355_9_gram5_right := by decide +kernel

private def box11355_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341))).map Grid.toRows)
private def box11355_9_gram6_run0 : Option (Grid 12) := box11355_9_gram6_run0Rows.map Grid.ofRows
private theorem box11355_9_gram6_run0_eq : (box11355_9_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341)) = box11355_9_gram6_run0 := by decide +kernel

private theorem box11355_9_gram6_run : box11355_9_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341) = box11355_9_gram6_run0 :=
  box11355_9_gram6_run0_eq

def box11355_9_gram6 : Tree 12 := .close 2 0xa6436341
private theorem box11355_9_gram6_checked : box11355_9_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_9_gram6_run (by decide +kernel)

private def box11355_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram5_right.bind (run row11355Orientation.signs 28 0x8431849081a991a4a873814390438043849093a78496a1b487b397838673b143904397a176a1b3a793b663b4a1b4ba64b643b14390414031))).map Grid.toRows)
private def box11355_9_gram7_run0 : Option (Grid 12) := box11355_9_gram7_run0Rows.map Grid.ofRows
private theorem box11355_9_gram7_run0_eq : (box11355_9_gram5_right.bind (run row11355Orientation.signs 28 0x8431849081a991a4a873814390438043849093a78496a1b487b397838673b143904397a176a1b3a793b663b4a1b4ba64b643b14390414031)) = box11355_9_gram7_run0 := by decide +kernel

private theorem box11355_9_gram7_run : box11355_9_gram5_right.bind (run row11355Orientation.signs 28 0x8431849081a991a4a873814390438043849093a78496a1b487b397838673b143904397a176a1b3a793b663b4a1b4ba64b643b14390414031) = box11355_9_gram7_run0 :=
  box11355_9_gram7_run0_eq

def box11355_9_gram7 : Tree 12 := .close 28 0x8431849081a991a4a873814390438043849093a78496a1b487b397838673b143904397a176a1b3a793b663b4a1b4ba64b643b14390414031
private theorem box11355_9_gram7_checked : box11355_9_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_9_gram7_run (by decide +kernel)

def box11355_9_gram5 : Tree 12 := .split 1 0x87b3 3 4 (43281190780066) box11355_9_gram6 box11355_9_gram7
private theorem box11355_9_gram5_checked : box11355_9_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_9_gram5_run box11355_9_gram5_left_eq box11355_9_gram5_right_eq box11355_9_gram6_checked box11355_9_gram7_checked

def box11355_9_gram3 : Tree 12 := .split 1 0x6341 3 10 (-138443428600065) box11355_9_gram4 box11355_9_gram5
private theorem box11355_9_gram3_checked : box11355_9_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_9_gram3_run box11355_9_gram3_left_eq box11355_9_gram3_right_eq box11355_9_gram4_checked box11355_9_gram5_checked

private def box11355_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram2_right.bind (run row11355Orientation.signs 14 0x978393b690b687b3b043b3a7a36460326031324063b4b04190414031))).map Grid.toRows)
private def box11355_9_gram8_run0 : Option (Grid 12) := box11355_9_gram8_run0Rows.map Grid.ofRows
private theorem box11355_9_gram8_run0_eq : (box11355_9_gram2_right.bind (run row11355Orientation.signs 14 0x978393b690b687b3b043b3a7a36460326031324063b4b04190414031)) = box11355_9_gram8_run0 := by decide +kernel

private theorem box11355_9_gram8_run : box11355_9_gram2_right.bind (run row11355Orientation.signs 14 0x978393b690b687b3b043b3a7a36460326031324063b4b04190414031) = box11355_9_gram8_run0 :=
  box11355_9_gram8_run0_eq

private def box11355_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram8_run0 0 0 3 10 (-136897875972522) false).map Grid.toRows)
private def box11355_9_gram8_left : Option (Grid 12) := box11355_9_gram8_leftRows.map Grid.ofRows
private theorem box11355_9_gram8_left_eq : splitChild? row11355Orientation.signs box11355_9_gram8_run0 0 0 3 10 (-136897875972522) false = box11355_9_gram8_left := by decide +kernel

private def box11355_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram8_run0 0 0 3 10 (-136897875972522) true).map Grid.toRows)
private def box11355_9_gram8_right : Option (Grid 12) := box11355_9_gram8_rightRows.map Grid.ofRows
private theorem box11355_9_gram8_right_eq : splitChild? row11355Orientation.signs box11355_9_gram8_run0 0 0 3 10 (-136897875972522) true = box11355_9_gram8_right := by decide +kernel

private def box11355_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram8_left.bind (run row11355Orientation.signs 2 0xa3b7ba43))).map Grid.toRows)
private def box11355_9_gram9_run0 : Option (Grid 12) := box11355_9_gram9_run0Rows.map Grid.ofRows
private theorem box11355_9_gram9_run0_eq : (box11355_9_gram8_left.bind (run row11355Orientation.signs 2 0xa3b7ba43)) = box11355_9_gram9_run0 := by decide +kernel

private theorem box11355_9_gram9_run : box11355_9_gram8_left.bind (run row11355Orientation.signs 2 0xa3b7ba43) = box11355_9_gram9_run0 :=
  box11355_9_gram9_run0_eq

def box11355_9_gram9 : Tree 12 := .close 2 0xa3b7ba43
private theorem box11355_9_gram9_checked : box11355_9_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11355_9_gram9_run (by decide +kernel)

private def box11355_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram8_right.bind (run row11355Orientation.signs 18 0x84a684968694a87387a186a1a831843181a9a84381438490849393a7978393a781a3a873))).map Grid.toRows)
private def box11355_9_gram10_run0 : Option (Grid 12) := box11355_9_gram10_run0Rows.map Grid.ofRows
private theorem box11355_9_gram10_run0_eq : (box11355_9_gram8_right.bind (run row11355Orientation.signs 18 0x84a684968694a87387a186a1a831843181a9a84381438490849393a7978393a781a3a873)) = box11355_9_gram10_run0 := by decide +kernel

private theorem box11355_9_gram10_run : box11355_9_gram8_right.bind (run row11355Orientation.signs 18 0x84a684968694a87387a186a1a831843181a9a84381438490849393a7978393a781a3a873) = box11355_9_gram10_run0 :=
  box11355_9_gram10_run0_eq

def box11355_9_gram10 : Tree 12 := .close 18 0x84a684968694a87387a186a1a831843181a9a84381438490849393a7978393a781a3a873
private theorem box11355_9_gram10_checked : box11355_9_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11355_9_gram10_run (by decide +kernel)

def box11355_9_gram8 : Tree 12 := .split 14 0x978393b690b687b3b043b3a7a36460326031324063b4b04190414031 3 10 (-136897875972522) box11355_9_gram9 box11355_9_gram10
private theorem box11355_9_gram8_checked : box11355_9_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11355_9_gram8_run box11355_9_gram8_left_eq box11355_9_gram8_right_eq box11355_9_gram9_checked box11355_9_gram10_checked

def box11355_9_gram2 : Tree 12 := .split 6 0xa1b4b3a763a7b17697a176a1 3 4 (63244974698219) box11355_9_gram3 box11355_9_gram8
private theorem box11355_9_gram2_checked : box11355_9_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_9_gram2_run box11355_9_gram2_left_eq box11355_9_gram2_right_eq box11355_9_gram3_checked box11355_9_gram8_checked

private def box11355_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram1_right.bind (run row11355Orientation.signs 3 0x93ba97a1b361))).map Grid.toRows)
private def box11355_9_gram11_run0 : Option (Grid 12) := box11355_9_gram11_run0Rows.map Grid.ofRows
private theorem box11355_9_gram11_run0_eq : (box11355_9_gram1_right.bind (run row11355Orientation.signs 3 0x93ba97a1b361)) = box11355_9_gram11_run0 := by decide +kernel

private theorem box11355_9_gram11_run : box11355_9_gram1_right.bind (run row11355Orientation.signs 3 0x93ba97a1b361) = box11355_9_gram11_run0 :=
  box11355_9_gram11_run0_eq

private def box11355_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram11_run0 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11355_9_gram11_left : Option (Grid 12) := box11355_9_gram11_leftRows.map Grid.ofRows
private theorem box11355_9_gram11_left_eq : splitChild? row11355Orientation.signs box11355_9_gram11_run0 0 0 3 4 (63244974698219) false = box11355_9_gram11_left := by decide +kernel

private def box11355_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_9_gram11_run0 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11355_9_gram11_right : Option (Grid 12) := box11355_9_gram11_rightRows.map Grid.ofRows
private theorem box11355_9_gram11_right_eq : splitChild? row11355Orientation.signs box11355_9_gram11_run0 0 0 3 4 (63244974698219) true = box11355_9_gram11_right := by decide +kernel

private def box11355_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram11_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341))).map Grid.toRows)
private def box11355_9_gram12_run0 : Option (Grid 12) := box11355_9_gram12_run0Rows.map Grid.ofRows
private theorem box11355_9_gram12_run0_eq : (box11355_9_gram11_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341)) = box11355_9_gram12_run0 := by decide +kernel

private theorem box11355_9_gram12_run : box11355_9_gram11_left.bind (run row11355Orientation.signs 5 0x309693a463a4a3646341) = box11355_9_gram12_run0 :=
  box11355_9_gram12_run0_eq

def box11355_9_gram12 : Tree 12 := .close 5 0x309693a463a4a3646341
private theorem box11355_9_gram12_checked : box11355_9_gram12.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box11355_9_gram12_run (by decide +kernel)

private def box11355_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram11_right.bind (run row11355Orientation.signs 25 0x41a991a7a1979783876186948143849090b690a49364603263a13240a3b963b4a0b48493b04393a1b3419341b04190414031))).map Grid.toRows)
private def box11355_9_gram13_run0 : Option (Grid 12) := box11355_9_gram13_run0Rows.map Grid.ofRows
private theorem box11355_9_gram13_run0_eq : (box11355_9_gram11_right.bind (run row11355Orientation.signs 25 0x41a991a7a1979783876186948143849090b690a49364603263a13240a3b963b4a0b48493b04393a1b3419341b04190414031)) = box11355_9_gram13_run0 := by decide +kernel

private theorem box11355_9_gram13_run : box11355_9_gram11_right.bind (run row11355Orientation.signs 25 0x41a991a7a1979783876186948143849090b690a49364603263a13240a3b963b4a0b48493b04393a1b3419341b04190414031) = box11355_9_gram13_run0 :=
  box11355_9_gram13_run0_eq

def box11355_9_gram13 : Tree 12 := .close 25 0x41a991a7a1979783876186948143849090b690a49364603263a13240a3b963b4a0b48493b04393a1b3419341b04190414031
private theorem box11355_9_gram13_checked : box11355_9_gram13.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box11355_9_gram13_run (by decide +kernel)

def box11355_9_gram11 : Tree 12 := .split 3 0x93ba97a1b361 3 4 (63244974698219) box11355_9_gram12 box11355_9_gram13
private theorem box11355_9_gram11_checked : box11355_9_gram11.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11355_9_gram11_run box11355_9_gram11_left_eq box11355_9_gram11_right_eq box11355_9_gram12_checked box11355_9_gram13_checked

def box11355_9_gram1 : Tree 12 := .split 2 0xa1b4b176 3 10 (-100068088020681) box11355_9_gram2 box11355_9_gram11
private theorem box11355_9_gram1_checked : box11355_9_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_9_gram1_run box11355_9_gram1_left_eq box11355_9_gram1_right_eq box11355_9_gram2_checked box11355_9_gram11_checked

private def box11355_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_9_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_9_gram14_run0 : Option (Grid 12) := box11355_9_gram14_run0Rows.map Grid.ofRows
private theorem box11355_9_gram14_run0_eq : (box11355_9_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_9_gram14_run0 := by decide +kernel

private theorem box11355_9_gram14_run : box11355_9_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_9_gram14_run0 :=
  box11355_9_gram14_run0_eq

def box11355_9_gram14 : Tree 12 := .close 1 0x3041
private theorem box11355_9_gram14_checked : box11355_9_gram14.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_9_gram14_run (by decide +kernel)

def box11355_9_gram0 : Tree 12 := .split 4 0xa3b797a663b476a1 3 4 (103172542534525) box11355_9_gram1 box11355_9_gram14
private theorem box11355_9_gram0_checked : box11355_9_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_9_start = true :=
  Tree.checkToFrom_split_eq box11355_9_gram0_run box11355_9_gram0_left_eq box11355_9_gram0_right_eq box11355_9_gram1_checked box11355_9_gram14_checked

def box11355_9 : CoherenceTree 12 := .box box11355_9_gram0

theorem box11355_9_checked : box11355_9.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11355_9_gram0)
    box11355_9_start_eq box11355_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
