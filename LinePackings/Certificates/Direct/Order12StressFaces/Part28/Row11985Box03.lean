module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11985_3_start : Option (Grid 12) := box11985_3_startRows.map Grid.ofRows
private theorem box11985_3_start_eq : (some (angleStart row11985Pattern row11985Cuts (204896190859312, 205265626766245))) = box11985_3_start := by decide +kernel

private def box11985_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_start.bind (run row11985Orientation.signs 6 0x4296213092b6b27693723270))).map Grid.toRows)
private def box11985_3_gram0_run0 : Option (Grid 12) := box11985_3_gram0_run0Rows.map Grid.ofRows
private theorem box11985_3_gram0_run0_eq : (box11985_3_start.bind (run row11985Orientation.signs 6 0x4296213092b6b27693723270)) = box11985_3_gram0_run0 := by decide +kernel

private theorem box11985_3_gram0_run : box11985_3_start.bind (run row11985Orientation.signs 6 0x4296213092b6b27693723270) = box11985_3_gram0_run0 :=
  box11985_3_gram0_run0_eq

private def box11985_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram0_run0 0 0 5 11 (-111046945961444) false).map Grid.toRows)
private def box11985_3_gram0_left : Option (Grid 12) := box11985_3_gram0_leftRows.map Grid.ofRows
private theorem box11985_3_gram0_left_eq : splitChild? row11985Orientation.signs box11985_3_gram0_run0 0 0 5 11 (-111046945961444) false = box11985_3_gram0_left := by decide +kernel

private def box11985_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram0_run0 0 0 5 11 (-111046945961444) true).map Grid.toRows)
private def box11985_3_gram0_right : Option (Grid 12) := box11985_3_gram0_rightRows.map Grid.ofRows
private theorem box11985_3_gram0_right_eq : splitChild? row11985Orientation.signs box11985_3_gram0_run0 0 0 5 11 (-111046945961444) true = box11985_3_gram0_right := by decide +kernel

private def box11985_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram0_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_3_gram1_run0 : Option (Grid 12) := box11985_3_gram1_run0Rows.map Grid.ofRows
private theorem box11985_3_gram1_run0_eq : (box11985_3_gram0_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_3_gram1_run0 := by decide +kernel

private theorem box11985_3_gram1_run : box11985_3_gram0_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_3_gram1_run0 :=
  box11985_3_gram1_run0_eq

private def box11985_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram1_run0 0 0 5 9 (-77820545077853) false).map Grid.toRows)
private def box11985_3_gram1_left : Option (Grid 12) := box11985_3_gram1_leftRows.map Grid.ofRows
private theorem box11985_3_gram1_left_eq : splitChild? row11985Orientation.signs box11985_3_gram1_run0 0 0 5 9 (-77820545077853) false = box11985_3_gram1_left := by decide +kernel

private def box11985_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram1_run0 0 0 5 9 (-77820545077853) true).map Grid.toRows)
private def box11985_3_gram1_right : Option (Grid 12) := box11985_3_gram1_rightRows.map Grid.ofRows
private theorem box11985_3_gram1_right_eq : splitChild? row11985Orientation.signs box11985_3_gram1_run0 0 0 5 9 (-77820545077853) true = box11985_3_gram1_right := by decide +kernel

private def box11985_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_3_gram2_run0 : Option (Grid 12) := box11985_3_gram2_run0Rows.map Grid.ofRows
private theorem box11985_3_gram2_run0_eq : (box11985_3_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_3_gram2_run0 := by decide +kernel

private theorem box11985_3_gram2_run : box11985_3_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_3_gram2_run0 :=
  box11985_3_gram2_run0_eq

def box11985_3_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_3_gram2_checked : box11985_3_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram2_run (by decide +kernel)

private theorem box11985_3_gram3_run : box11985_3_gram1_right.bind (run row11985Orientation.signs 0 0x0) = box11985_3_gram1_right :=
  run_from_zero row11985Orientation.signs 0 box11985_3_gram1_right

private def box11985_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram1_right 0 0 5 11 (-155475906464991) false).map Grid.toRows)
private def box11985_3_gram3_left : Option (Grid 12) := box11985_3_gram3_leftRows.map Grid.ofRows
private theorem box11985_3_gram3_left_eq : splitChild? row11985Orientation.signs box11985_3_gram1_right 0 0 5 11 (-155475906464991) false = box11985_3_gram3_left := by decide +kernel

private def box11985_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram1_right 0 0 5 11 (-155475906464991) true).map Grid.toRows)
private def box11985_3_gram3_right : Option (Grid 12) := box11985_3_gram3_rightRows.map Grid.ofRows
private theorem box11985_3_gram3_right_eq : splitChild? row11985Orientation.signs box11985_3_gram1_right 0 0 5 11 (-155475906464991) true = box11985_3_gram3_right := by decide +kernel

private def box11985_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_3_gram4_run0 : Option (Grid 12) := box11985_3_gram4_run0Rows.map Grid.ofRows
private theorem box11985_3_gram4_run0_eq : (box11985_3_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_3_gram4_run0 := by decide +kernel

private theorem box11985_3_gram4_run : box11985_3_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_3_gram4_run0 :=
  box11985_3_gram4_run0_eq

def box11985_3_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_3_gram4_checked : box11985_3_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram4_run (by decide +kernel)

private def box11985_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram3_right.bind (run row11985Orientation.signs 3 0x74ba54baa7b5))).map Grid.toRows)
private def box11985_3_gram5_run0 : Option (Grid 12) := box11985_3_gram5_run0Rows.map Grid.ofRows
private theorem box11985_3_gram5_run0_eq : (box11985_3_gram3_right.bind (run row11985Orientation.signs 3 0x74ba54baa7b5)) = box11985_3_gram5_run0 := by decide +kernel

private theorem box11985_3_gram5_run : box11985_3_gram3_right.bind (run row11985Orientation.signs 3 0x74ba54baa7b5) = box11985_3_gram5_run0 :=
  box11985_3_gram5_run0_eq

private def box11985_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram5_run0 0 0 5 9 (-47324405117248) false).map Grid.toRows)
private def box11985_3_gram5_left : Option (Grid 12) := box11985_3_gram5_leftRows.map Grid.ofRows
private theorem box11985_3_gram5_left_eq : splitChild? row11985Orientation.signs box11985_3_gram5_run0 0 0 5 9 (-47324405117248) false = box11985_3_gram5_left := by decide +kernel

private def box11985_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram5_run0 0 0 5 9 (-47324405117248) true).map Grid.toRows)
private def box11985_3_gram5_right : Option (Grid 12) := box11985_3_gram5_rightRows.map Grid.ofRows
private theorem box11985_3_gram5_right_eq : splitChild? row11985Orientation.signs box11985_3_gram5_run0 0 0 5 9 (-47324405117248) true = box11985_3_gram5_right := by decide +kernel

private def box11985_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram5_left.bind (run row11985Orientation.signs 19 0x51b7b1947194519451b2b172b45251424271b197b2967495917254ba42b992b6b29692b5b495))).map Grid.toRows)
private def box11985_3_gram6_run0 : Option (Grid 12) := box11985_3_gram6_run0Rows.map Grid.ofRows
private theorem box11985_3_gram6_run0_eq : (box11985_3_gram5_left.bind (run row11985Orientation.signs 19 0x51b7b1947194519451b2b172b45251424271b197b2967495917254ba42b992b6b29692b5b495)) = box11985_3_gram6_run0 := by decide +kernel

private theorem box11985_3_gram6_run : box11985_3_gram5_left.bind (run row11985Orientation.signs 19 0x51b7b1947194519451b2b172b45251424271b197b2967495917254ba42b992b6b29692b5b495) = box11985_3_gram6_run0 :=
  box11985_3_gram6_run0_eq

def box11985_3_gram6 : Tree 12 := .close 19 0x51b7b1947194519451b2b172b45251424271b197b2967495917254ba42b992b6b29692b5b495
private theorem box11985_3_gram6_checked : box11985_3_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram6_run (by decide +kernel)

private def box11985_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram5_right.bind (run row11985Orientation.signs 5 0x92b6b29592b67495b295))).map Grid.toRows)
private def box11985_3_gram7_run0 : Option (Grid 12) := box11985_3_gram7_run0Rows.map Grid.ofRows
private theorem box11985_3_gram7_run0_eq : (box11985_3_gram5_right.bind (run row11985Orientation.signs 5 0x92b6b29592b67495b295)) = box11985_3_gram7_run0 := by decide +kernel

private theorem box11985_3_gram7_run : box11985_3_gram5_right.bind (run row11985Orientation.signs 5 0x92b6b29592b67495b295) = box11985_3_gram7_run0 :=
  box11985_3_gram7_run0_eq

private def box11985_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram7_run0 0 0 5 11 (-133261426213218) false).map Grid.toRows)
private def box11985_3_gram7_left : Option (Grid 12) := box11985_3_gram7_leftRows.map Grid.ofRows
private theorem box11985_3_gram7_left_eq : splitChild? row11985Orientation.signs box11985_3_gram7_run0 0 0 5 11 (-133261426213218) false = box11985_3_gram7_left := by decide +kernel

private def box11985_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram7_run0 0 0 5 11 (-133261426213218) true).map Grid.toRows)
private def box11985_3_gram7_right : Option (Grid 12) := box11985_3_gram7_rightRows.map Grid.ofRows
private theorem box11985_3_gram7_right_eq : splitChild? row11985Orientation.signs box11985_3_gram7_run0 0 0 5 11 (-133261426213218) true = box11985_3_gram7_right := by decide +kernel

private def box11985_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram7_left.bind (run row11985Orientation.signs 20 0xb194915451b2b172b45251424271213054ba42b93298b19792b6b296429692b582b5b4a5b4959172))).map Grid.toRows)
private def box11985_3_gram8_run0 : Option (Grid 12) := box11985_3_gram8_run0Rows.map Grid.ofRows
private theorem box11985_3_gram8_run0_eq : (box11985_3_gram7_left.bind (run row11985Orientation.signs 20 0xb194915451b2b172b45251424271213054ba42b93298b19792b6b296429692b582b5b4a5b4959172)) = box11985_3_gram8_run0 := by decide +kernel

private theorem box11985_3_gram8_run : box11985_3_gram7_left.bind (run row11985Orientation.signs 20 0xb194915451b2b172b45251424271213054ba42b93298b19792b6b296429692b582b5b4a5b4959172) = box11985_3_gram8_run0 :=
  box11985_3_gram8_run0_eq

def box11985_3_gram8 : Tree 12 := .close 20 0xb194915451b2b172b45251424271213054ba42b93298b19792b6b296429692b582b5b4a5b4959172
private theorem box11985_3_gram8_checked : box11985_3_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram8_run (by decide +kernel)

private def box11985_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram7_right.bind (run row11985Orientation.signs 11 0x91a7a19791a4a194a1729172a9b5a975a275a7b5a2b5))).map Grid.toRows)
private def box11985_3_gram9_run0 : Option (Grid 12) := box11985_3_gram9_run0Rows.map Grid.ofRows
private theorem box11985_3_gram9_run0_eq : (box11985_3_gram7_right.bind (run row11985Orientation.signs 11 0x91a7a19791a4a194a1729172a9b5a975a275a7b5a2b5)) = box11985_3_gram9_run0 := by decide +kernel

private theorem box11985_3_gram9_run : box11985_3_gram7_right.bind (run row11985Orientation.signs 11 0x91a7a19791a4a194a1729172a9b5a975a275a7b5a2b5) = box11985_3_gram9_run0 :=
  box11985_3_gram9_run0_eq

def box11985_3_gram9 : Tree 12 := .close 11 0x91a7a19791a4a194a1729172a9b5a975a275a7b5a2b5
private theorem box11985_3_gram9_checked : box11985_3_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram9_run (by decide +kernel)

def box11985_3_gram7 : Tree 12 := .split 5 0x92b6b29592b67495b295 5 11 (-133261426213218) box11985_3_gram8 box11985_3_gram9
private theorem box11985_3_gram7_checked : box11985_3_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram7_run box11985_3_gram7_left_eq box11985_3_gram7_right_eq box11985_3_gram8_checked box11985_3_gram9_checked

def box11985_3_gram5 : Tree 12 := .split 3 0x74ba54baa7b5 5 9 (-47324405117248) box11985_3_gram6 box11985_3_gram7
private theorem box11985_3_gram5_checked : box11985_3_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram5_run box11985_3_gram5_left_eq box11985_3_gram5_right_eq box11985_3_gram6_checked box11985_3_gram7_checked

def box11985_3_gram3 : Tree 12 := .split 0 0x0 5 11 (-155475906464991) box11985_3_gram4 box11985_3_gram5
private theorem box11985_3_gram3_checked : box11985_3_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram3_run box11985_3_gram3_left_eq box11985_3_gram3_right_eq box11985_3_gram4_checked box11985_3_gram5_checked

def box11985_3_gram1 : Tree 12 := .split 1 0xb495 5 9 (-77820545077853) box11985_3_gram2 box11985_3_gram3
private theorem box11985_3_gram1_checked : box11985_3_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram1_run box11985_3_gram1_left_eq box11985_3_gram1_right_eq box11985_3_gram2_checked box11985_3_gram3_checked

private theorem box11985_3_gram10_run : box11985_3_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_3_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_3_gram0_right

private def box11985_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram0_right 0 0 5 9 (-103760822277108) false).map Grid.toRows)
private def box11985_3_gram10_left : Option (Grid 12) := box11985_3_gram10_leftRows.map Grid.ofRows
private theorem box11985_3_gram10_left_eq : splitChild? row11985Orientation.signs box11985_3_gram0_right 0 0 5 9 (-103760822277108) false = box11985_3_gram10_left := by decide +kernel

private def box11985_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram0_right 0 0 5 9 (-103760822277108) true).map Grid.toRows)
private def box11985_3_gram10_right : Option (Grid 12) := box11985_3_gram10_rightRows.map Grid.ofRows
private theorem box11985_3_gram10_right_eq : splitChild? row11985Orientation.signs box11985_3_gram0_right 0 0 5 9 (-103760822277108) true = box11985_3_gram10_right := by decide +kernel

private def box11985_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram10_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_3_gram11_run0 : Option (Grid 12) := box11985_3_gram11_run0Rows.map Grid.ofRows
private theorem box11985_3_gram11_run0_eq : (box11985_3_gram10_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_3_gram11_run0 := by decide +kernel

private theorem box11985_3_gram11_run : box11985_3_gram10_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_3_gram11_run0 :=
  box11985_3_gram11_run0_eq

private def box11985_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram11_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box11985_3_gram11_left : Option (Grid 12) := box11985_3_gram11_leftRows.map Grid.ofRows
private theorem box11985_3_gram11_left_eq : splitChild? row11985Orientation.signs box11985_3_gram11_run0 0 0 5 11 (-63937605559043) false = box11985_3_gram11_left := by decide +kernel

private def box11985_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram11_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box11985_3_gram11_right : Option (Grid 12) := box11985_3_gram11_rightRows.map Grid.ofRows
private theorem box11985_3_gram11_right_eq : splitChild? row11985Orientation.signs box11985_3_gram11_run0 0 0 5 11 (-63937605559043) true = box11985_3_gram11_right := by decide +kernel

private def box11985_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram11_left.bind (run row11985Orientation.signs 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_3_gram12_run0 : Option (Grid 12) := box11985_3_gram12_run0Rows.map Grid.ofRows
private theorem box11985_3_gram12_run0_eq : (box11985_3_gram11_left.bind (run row11985Orientation.signs 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495)) = box11985_3_gram12_run0 := by decide +kernel

private theorem box11985_3_gram12_run : box11985_3_gram11_left.bind (run row11985Orientation.signs 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495) = box11985_3_gram12_run0 :=
  box11985_3_gram12_run0_eq

def box11985_3_gram12 : Tree 12 := .close 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495
private theorem box11985_3_gram12_checked : box11985_3_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram12_run (by decide +kernel)

private def box11985_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5))).map Grid.toRows)
private def box11985_3_gram13_run0 : Option (Grid 12) := box11985_3_gram13_run0Rows.map Grid.ofRows
private theorem box11985_3_gram13_run0_eq : (box11985_3_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5)) = box11985_3_gram13_run0 := by decide +kernel

private theorem box11985_3_gram13_run : box11985_3_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5) = box11985_3_gram13_run0 :=
  box11985_3_gram13_run0_eq

def box11985_3_gram13 : Tree 12 := .close 5 0x31202197917474baa7b5
private theorem box11985_3_gram13_checked : box11985_3_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram13_run (by decide +kernel)

def box11985_3_gram11 : Tree 12 := .split 1 0xb495 5 11 (-63937605559043) box11985_3_gram12 box11985_3_gram13
private theorem box11985_3_gram11_checked : box11985_3_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram11_run box11985_3_gram11_left_eq box11985_3_gram11_right_eq box11985_3_gram12_checked box11985_3_gram13_checked

private theorem box11985_3_gram14_run : box11985_3_gram10_right.bind (run row11985Orientation.signs 0 0x0) = box11985_3_gram10_right :=
  run_from_zero row11985Orientation.signs 0 box11985_3_gram10_right

private def box11985_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram10_right 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box11985_3_gram14_left : Option (Grid 12) := box11985_3_gram14_leftRows.map Grid.ofRows
private theorem box11985_3_gram14_left_eq : splitChild? row11985Orientation.signs box11985_3_gram10_right 0 0 5 11 (-63937605559043) false = box11985_3_gram14_left := by decide +kernel

private def box11985_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram10_right 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box11985_3_gram14_right : Option (Grid 12) := box11985_3_gram14_rightRows.map Grid.ofRows
private theorem box11985_3_gram14_right_eq : splitChild? row11985Orientation.signs box11985_3_gram10_right 0 0 5 11 (-63937605559043) true = box11985_3_gram14_right := by decide +kernel

private theorem box11985_3_gram15_run : box11985_3_gram14_left.bind (run row11985Orientation.signs 0 0x0) = box11985_3_gram14_left :=
  run_from_zero row11985Orientation.signs 0 box11985_3_gram14_left

private def box11985_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram14_left 0 0 5 9 (-60294543716875) false).map Grid.toRows)
private def box11985_3_gram15_left : Option (Grid 12) := box11985_3_gram15_leftRows.map Grid.ofRows
private theorem box11985_3_gram15_left_eq : splitChild? row11985Orientation.signs box11985_3_gram14_left 0 0 5 9 (-60294543716875) false = box11985_3_gram15_left := by decide +kernel

private def box11985_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram14_left 0 0 5 9 (-60294543716875) true).map Grid.toRows)
private def box11985_3_gram15_right : Option (Grid 12) := box11985_3_gram15_rightRows.map Grid.ofRows
private theorem box11985_3_gram15_right_eq : splitChild? row11985Orientation.signs box11985_3_gram14_left 0 0 5 9 (-60294543716875) true = box11985_3_gram15_right := by decide +kernel

private theorem box11985_3_gram16_run : box11985_3_gram15_left.bind (run row11985Orientation.signs 0 0x0) = box11985_3_gram15_left :=
  run_from_zero row11985Orientation.signs 0 box11985_3_gram15_left

private def box11985_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram15_left 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box11985_3_gram16_left : Option (Grid 12) := box11985_3_gram16_leftRows.map Grid.ofRows
private theorem box11985_3_gram16_left_eq : splitChild? row11985Orientation.signs box11985_3_gram15_left 0 0 5 11 (-87492275760244) false = box11985_3_gram16_left := by decide +kernel

private def box11985_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram15_left 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box11985_3_gram16_right : Option (Grid 12) := box11985_3_gram16_rightRows.map Grid.ofRows
private theorem box11985_3_gram16_right_eq : splitChild? row11985Orientation.signs box11985_3_gram15_left 0 0 5 11 (-87492275760244) true = box11985_3_gram16_right := by decide +kernel

private def box11985_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram16_left.bind (run row11985Orientation.signs 11 0x92b6b29692b6b29674ba54ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_3_gram17_run0 : Option (Grid 12) := box11985_3_gram17_run0Rows.map Grid.ofRows
private theorem box11985_3_gram17_run0_eq : (box11985_3_gram16_left.bind (run row11985Orientation.signs 11 0x92b6b29692b6b29674ba54ba92b6b296a7b592b5b495)) = box11985_3_gram17_run0 := by decide +kernel

private theorem box11985_3_gram17_run : box11985_3_gram16_left.bind (run row11985Orientation.signs 11 0x92b6b29692b6b29674ba54ba92b6b296a7b592b5b495) = box11985_3_gram17_run0 :=
  box11985_3_gram17_run0_eq

private def box11985_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram17_run0 0 0 5 9 (-82027682996992) false).map Grid.toRows)
private def box11985_3_gram17_left : Option (Grid 12) := box11985_3_gram17_leftRows.map Grid.ofRows
private theorem box11985_3_gram17_left_eq : splitChild? row11985Orientation.signs box11985_3_gram17_run0 0 0 5 9 (-82027682996992) false = box11985_3_gram17_left := by decide +kernel

private def box11985_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram17_run0 0 0 5 9 (-82027682996992) true).map Grid.toRows)
private def box11985_3_gram17_right : Option (Grid 12) := box11985_3_gram17_rightRows.map Grid.ofRows
private theorem box11985_3_gram17_right_eq : splitChild? row11985Orientation.signs box11985_3_gram17_run0 0 0 5 9 (-82027682996992) true = box11985_3_gram17_right := by decide +kernel

private def box11985_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram17_left.bind (run row11985Orientation.signs 10 0xb572724174ba42b9429792b6b29692b5b4957495))).map Grid.toRows)
private def box11985_3_gram18_run0 : Option (Grid 12) := box11985_3_gram18_run0Rows.map Grid.ofRows
private theorem box11985_3_gram18_run0_eq : (box11985_3_gram17_left.bind (run row11985Orientation.signs 10 0xb572724174ba42b9429792b6b29692b5b4957495)) = box11985_3_gram18_run0 := by decide +kernel

private theorem box11985_3_gram18_run : box11985_3_gram17_left.bind (run row11985Orientation.signs 10 0xb572724174ba42b9429792b6b29692b5b4957495) = box11985_3_gram18_run0 :=
  box11985_3_gram18_run0_eq

def box11985_3_gram18 : Tree 12 := .close 10 0xb572724174ba42b9429792b6b29692b5b4957495
private theorem box11985_3_gram18_checked : box11985_3_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram18_run (by decide +kernel)

private def box11985_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram17_right.bind (run row11985Orientation.signs 2 0x7495a975))).map Grid.toRows)
private def box11985_3_gram19_run0 : Option (Grid 12) := box11985_3_gram19_run0Rows.map Grid.ofRows
private theorem box11985_3_gram19_run0_eq : (box11985_3_gram17_right.bind (run row11985Orientation.signs 2 0x7495a975)) = box11985_3_gram19_run0 := by decide +kernel

private theorem box11985_3_gram19_run : box11985_3_gram17_right.bind (run row11985Orientation.signs 2 0x7495a975) = box11985_3_gram19_run0 :=
  box11985_3_gram19_run0_eq

private def box11985_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram19_run0 0 0 5 11 (-99269610860844) false).map Grid.toRows)
private def box11985_3_gram19_left : Option (Grid 12) := box11985_3_gram19_leftRows.map Grid.ofRows
private theorem box11985_3_gram19_left_eq : splitChild? row11985Orientation.signs box11985_3_gram19_run0 0 0 5 11 (-99269610860844) false = box11985_3_gram19_left := by decide +kernel

private def box11985_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram19_run0 0 0 5 11 (-99269610860844) true).map Grid.toRows)
private def box11985_3_gram19_right : Option (Grid 12) := box11985_3_gram19_rightRows.map Grid.ofRows
private theorem box11985_3_gram19_right_eq : splitChild? row11985Orientation.signs box11985_3_gram19_run0 0 0 5 11 (-99269610860844) true = box11985_3_gram19_right := by decide +kernel

private def box11985_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram19_left.bind (run row11985Orientation.signs 10 0x974174ba91a7a197a9b5a7b597b5a19471949172))).map Grid.toRows)
private def box11985_3_gram20_run0 : Option (Grid 12) := box11985_3_gram20_run0Rows.map Grid.ofRows
private theorem box11985_3_gram20_run0_eq : (box11985_3_gram19_left.bind (run row11985Orientation.signs 10 0x974174ba91a7a197a9b5a7b597b5a19471949172)) = box11985_3_gram20_run0 := by decide +kernel

private theorem box11985_3_gram20_run : box11985_3_gram19_left.bind (run row11985Orientation.signs 10 0x974174ba91a7a197a9b5a7b597b5a19471949172) = box11985_3_gram20_run0 :=
  box11985_3_gram20_run0_eq

def box11985_3_gram20 : Tree 12 := .close 10 0x974174ba91a7a197a9b5a7b597b5a19471949172
private theorem box11985_3_gram20_checked : box11985_3_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram20_run (by decide +kernel)

private def box11985_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram19_right.bind (run row11985Orientation.signs 10 0x974174ba91a7a9b5a7b597b5b495a19471949172))).map Grid.toRows)
private def box11985_3_gram21_run0 : Option (Grid 12) := box11985_3_gram21_run0Rows.map Grid.ofRows
private theorem box11985_3_gram21_run0_eq : (box11985_3_gram19_right.bind (run row11985Orientation.signs 10 0x974174ba91a7a9b5a7b597b5b495a19471949172)) = box11985_3_gram21_run0 := by decide +kernel

private theorem box11985_3_gram21_run : box11985_3_gram19_right.bind (run row11985Orientation.signs 10 0x974174ba91a7a9b5a7b597b5b495a19471949172) = box11985_3_gram21_run0 :=
  box11985_3_gram21_run0_eq

def box11985_3_gram21 : Tree 12 := .close 10 0x974174ba91a7a9b5a7b597b5b495a19471949172
private theorem box11985_3_gram21_checked : box11985_3_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram21_run (by decide +kernel)

def box11985_3_gram19 : Tree 12 := .split 2 0x7495a975 5 11 (-99269610860844) box11985_3_gram20 box11985_3_gram21
private theorem box11985_3_gram19_checked : box11985_3_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram19_run box11985_3_gram19_left_eq box11985_3_gram19_right_eq box11985_3_gram20_checked box11985_3_gram21_checked

def box11985_3_gram17 : Tree 12 := .split 11 0x92b6b29692b6b29674ba54ba92b6b296a7b592b5b495 5 9 (-82027682996992) box11985_3_gram18 box11985_3_gram19
private theorem box11985_3_gram17_checked : box11985_3_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram17_run box11985_3_gram17_left_eq box11985_3_gram17_right_eq box11985_3_gram18_checked box11985_3_gram19_checked

private def box11985_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_3_gram22_run0 : Option (Grid 12) := box11985_3_gram22_run0Rows.map Grid.ofRows
private theorem box11985_3_gram22_run0_eq : (box11985_3_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_3_gram22_run0 := by decide +kernel

private theorem box11985_3_gram22_run : box11985_3_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_3_gram22_run0 :=
  box11985_3_gram22_run0_eq

private def box11985_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram22_run0 0 0 5 9 (-82027682996992) false).map Grid.toRows)
private def box11985_3_gram22_left : Option (Grid 12) := box11985_3_gram22_leftRows.map Grid.ofRows
private theorem box11985_3_gram22_left_eq : splitChild? row11985Orientation.signs box11985_3_gram22_run0 0 0 5 9 (-82027682996992) false = box11985_3_gram22_left := by decide +kernel

private def box11985_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram22_run0 0 0 5 9 (-82027682996992) true).map Grid.toRows)
private def box11985_3_gram22_right : Option (Grid 12) := box11985_3_gram22_rightRows.map Grid.ofRows
private theorem box11985_3_gram22_right_eq : splitChild? row11985Orientation.signs box11985_3_gram22_run0 0 0 5 9 (-82027682996992) true = box11985_3_gram22_right := by decide +kernel

private def box11985_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram22_left.bind (run row11985Orientation.signs 6 0x92b6b28574ba97b5b4958295))).map Grid.toRows)
private def box11985_3_gram23_run0 : Option (Grid 12) := box11985_3_gram23_run0Rows.map Grid.ofRows
private theorem box11985_3_gram23_run0_eq : (box11985_3_gram22_left.bind (run row11985Orientation.signs 6 0x92b6b28574ba97b5b4958295)) = box11985_3_gram23_run0 := by decide +kernel

private theorem box11985_3_gram23_run : box11985_3_gram22_left.bind (run row11985Orientation.signs 6 0x92b6b28574ba97b5b4958295) = box11985_3_gram23_run0 :=
  box11985_3_gram23_run0_eq

private def box11985_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram23_run0 0 0 5 11 (-75714940659644) false).map Grid.toRows)
private def box11985_3_gram23_left : Option (Grid 12) := box11985_3_gram23_leftRows.map Grid.ofRows
private theorem box11985_3_gram23_left_eq : splitChild? row11985Orientation.signs box11985_3_gram23_run0 0 0 5 11 (-75714940659644) false = box11985_3_gram23_left := by decide +kernel

private def box11985_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram23_run0 0 0 5 11 (-75714940659644) true).map Grid.toRows)
private def box11985_3_gram23_right : Option (Grid 12) := box11985_3_gram23_rightRows.map Grid.ofRows
private theorem box11985_3_gram23_right_eq : splitChild? row11985Orientation.signs box11985_3_gram23_run0 0 0 5 11 (-75714940659644) true = box11985_3_gram23_right := by decide +kernel

private def box11985_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram23_left.bind (run row11985Orientation.signs 8 0x9174917274ba92b6b296a7b597b592b5))).map Grid.toRows)
private def box11985_3_gram24_run0 : Option (Grid 12) := box11985_3_gram24_run0Rows.map Grid.ofRows
private theorem box11985_3_gram24_run0_eq : (box11985_3_gram23_left.bind (run row11985Orientation.signs 8 0x9174917274ba92b6b296a7b597b592b5)) = box11985_3_gram24_run0 := by decide +kernel

private theorem box11985_3_gram24_run : box11985_3_gram23_left.bind (run row11985Orientation.signs 8 0x9174917274ba92b6b296a7b597b592b5) = box11985_3_gram24_run0 :=
  box11985_3_gram24_run0_eq

def box11985_3_gram24 : Tree 12 := .close 8 0x9174917274ba92b6b296a7b597b592b5
private theorem box11985_3_gram24_checked : box11985_3_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram24_run (by decide +kernel)

private def box11985_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram23_right.bind (run row11985Orientation.signs 8 0x91749172974174baa7b597b571949172))).map Grid.toRows)
private def box11985_3_gram25_run0 : Option (Grid 12) := box11985_3_gram25_run0Rows.map Grid.ofRows
private theorem box11985_3_gram25_run0_eq : (box11985_3_gram23_right.bind (run row11985Orientation.signs 8 0x91749172974174baa7b597b571949172)) = box11985_3_gram25_run0 := by decide +kernel

private theorem box11985_3_gram25_run : box11985_3_gram23_right.bind (run row11985Orientation.signs 8 0x91749172974174baa7b597b571949172) = box11985_3_gram25_run0 :=
  box11985_3_gram25_run0_eq

def box11985_3_gram25 : Tree 12 := .close 8 0x91749172974174baa7b597b571949172
private theorem box11985_3_gram25_checked : box11985_3_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram25_run (by decide +kernel)

def box11985_3_gram23 : Tree 12 := .split 6 0x92b6b28574ba97b5b4958295 5 11 (-75714940659644) box11985_3_gram24 box11985_3_gram25
private theorem box11985_3_gram23_checked : box11985_3_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram23_run box11985_3_gram23_left_eq box11985_3_gram23_right_eq box11985_3_gram24_checked box11985_3_gram25_checked

private def box11985_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram22_right.bind (run row11985Orientation.signs 9 0xa194917292b6b276765265b9a9b597b5a975))).map Grid.toRows)
private def box11985_3_gram26_run0 : Option (Grid 12) := box11985_3_gram26_run0Rows.map Grid.ofRows
private theorem box11985_3_gram26_run0_eq : (box11985_3_gram22_right.bind (run row11985Orientation.signs 9 0xa194917292b6b276765265b9a9b597b5a975)) = box11985_3_gram26_run0 := by decide +kernel

private theorem box11985_3_gram26_run : box11985_3_gram22_right.bind (run row11985Orientation.signs 9 0xa194917292b6b276765265b9a9b597b5a975) = box11985_3_gram26_run0 :=
  box11985_3_gram26_run0_eq

private def box11985_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram26_run0 0 0 5 11 (-75714940659644) false).map Grid.toRows)
private def box11985_3_gram26_left : Option (Grid 12) := box11985_3_gram26_leftRows.map Grid.ofRows
private theorem box11985_3_gram26_left_eq : splitChild? row11985Orientation.signs box11985_3_gram26_run0 0 0 5 11 (-75714940659644) false = box11985_3_gram26_left := by decide +kernel

private def box11985_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram26_run0 0 0 5 11 (-75714940659644) true).map Grid.toRows)
private def box11985_3_gram26_right : Option (Grid 12) := box11985_3_gram26_rightRows.map Grid.ofRows
private theorem box11985_3_gram26_right_eq : splitChild? row11985Orientation.signs box11985_3_gram26_run0 0 0 5 11 (-75714940659644) true = box11985_3_gram26_right := by decide +kernel

private def box11985_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram26_left.bind (run row11985Orientation.signs 8 0x719474bab4a991a7a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_3_gram27_run0 : Option (Grid 12) := box11985_3_gram27_run0Rows.map Grid.ofRows
private theorem box11985_3_gram27_run0_eq : (box11985_3_gram26_left.bind (run row11985Orientation.signs 8 0x719474bab4a991a7a9b5a7b597b5b495)) = box11985_3_gram27_run0 := by decide +kernel

private theorem box11985_3_gram27_run : box11985_3_gram26_left.bind (run row11985Orientation.signs 8 0x719474bab4a991a7a9b5a7b597b5b495) = box11985_3_gram27_run0 :=
  box11985_3_gram27_run0_eq

def box11985_3_gram27 : Tree 12 := .close 8 0x719474bab4a991a7a9b5a7b597b5b495
private theorem box11985_3_gram27_checked : box11985_3_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram27_run (by decide +kernel)

private def box11985_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram26_right.bind (run row11985Orientation.signs 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_3_gram28_run0 : Option (Grid 12) := box11985_3_gram28_run0Rows.map Grid.ofRows
private theorem box11985_3_gram28_run0_eq : (box11985_3_gram26_right.bind (run row11985Orientation.signs 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5)) = box11985_3_gram28_run0 := by decide +kernel

private theorem box11985_3_gram28_run : box11985_3_gram26_right.bind (run row11985Orientation.signs 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5) = box11985_3_gram28_run0 :=
  box11985_3_gram28_run0_eq

def box11985_3_gram28 : Tree 12 := .close 10 0x974191a7a1947194917274bab4a9a9b5a7b597b5
private theorem box11985_3_gram28_checked : box11985_3_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram28_run (by decide +kernel)

def box11985_3_gram26 : Tree 12 := .split 9 0xa194917292b6b276765265b9a9b597b5a975 5 11 (-75714940659644) box11985_3_gram27 box11985_3_gram28
private theorem box11985_3_gram26_checked : box11985_3_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram26_run box11985_3_gram26_left_eq box11985_3_gram26_right_eq box11985_3_gram27_checked box11985_3_gram28_checked

def box11985_3_gram22 : Tree 12 := .split 1 0xa7b5 5 9 (-82027682996992) box11985_3_gram23 box11985_3_gram26
private theorem box11985_3_gram22_checked : box11985_3_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram22_run box11985_3_gram22_left_eq box11985_3_gram22_right_eq box11985_3_gram23_checked box11985_3_gram26_checked

def box11985_3_gram16 : Tree 12 := .split 0 0x0 5 11 (-87492275760244) box11985_3_gram17 box11985_3_gram22
private theorem box11985_3_gram16_checked : box11985_3_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram16_run box11985_3_gram16_left_eq box11985_3_gram16_right_eq box11985_3_gram17_checked box11985_3_gram22_checked

private theorem box11985_3_gram29_run : box11985_3_gram15_right.bind (run row11985Orientation.signs 0 0x0) = box11985_3_gram15_right :=
  run_from_zero row11985Orientation.signs 0 box11985_3_gram15_right

private def box11985_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram15_right 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box11985_3_gram29_left : Option (Grid 12) := box11985_3_gram29_leftRows.map Grid.ofRows
private theorem box11985_3_gram29_left_eq : splitChild? row11985Orientation.signs box11985_3_gram15_right 0 0 5 11 (-87492275760244) false = box11985_3_gram29_left := by decide +kernel

private def box11985_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram15_right 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box11985_3_gram29_right : Option (Grid 12) := box11985_3_gram29_rightRows.map Grid.ofRows
private theorem box11985_3_gram29_right_eq : splitChild? row11985Orientation.signs box11985_3_gram15_right 0 0 5 11 (-87492275760244) true = box11985_3_gram29_right := by decide +kernel

private def box11985_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram29_left.bind (run row11985Orientation.signs 4 0x54baa7b5a2b5b495))).map Grid.toRows)
private def box11985_3_gram30_run0 : Option (Grid 12) := box11985_3_gram30_run0Rows.map Grid.ofRows
private theorem box11985_3_gram30_run0_eq : (box11985_3_gram29_left.bind (run row11985Orientation.signs 4 0x54baa7b5a2b5b495)) = box11985_3_gram30_run0 := by decide +kernel

private theorem box11985_3_gram30_run : box11985_3_gram29_left.bind (run row11985Orientation.signs 4 0x54baa7b5a2b5b495) = box11985_3_gram30_run0 :=
  box11985_3_gram30_run0_eq

private def box11985_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram30_run0 0 0 5 9 (-38561404436759) false).map Grid.toRows)
private def box11985_3_gram30_left : Option (Grid 12) := box11985_3_gram30_leftRows.map Grid.ofRows
private theorem box11985_3_gram30_left_eq : splitChild? row11985Orientation.signs box11985_3_gram30_run0 0 0 5 9 (-38561404436759) false = box11985_3_gram30_left := by decide +kernel

private def box11985_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram30_run0 0 0 5 9 (-38561404436759) true).map Grid.toRows)
private def box11985_3_gram30_right : Option (Grid 12) := box11985_3_gram30_rightRows.map Grid.ofRows
private theorem box11985_3_gram30_right_eq : splitChild? row11985Orientation.signs box11985_3_gram30_run0 0 0 5 9 (-38561404436759) true = box11985_3_gram30_right := by decide +kernel

private def box11985_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram30_left.bind (run row11985Orientation.signs 26 0x51a7519751a4a194719491749172517221303210219792b6b2a572a5a27174bab49591a4a194917254baa9b597b5b4957495a975))).map Grid.toRows)
private def box11985_3_gram31_run0 : Option (Grid 12) := box11985_3_gram31_run0Rows.map Grid.ofRows
private theorem box11985_3_gram31_run0_eq : (box11985_3_gram30_left.bind (run row11985Orientation.signs 26 0x51a7519751a4a194719491749172517221303210219792b6b2a572a5a27174bab49591a4a194917254baa9b597b5b4957495a975)) = box11985_3_gram31_run0 := by decide +kernel

private theorem box11985_3_gram31_run : box11985_3_gram30_left.bind (run row11985Orientation.signs 26 0x51a7519751a4a194719491749172517221303210219792b6b2a572a5a27174bab49591a4a194917254baa9b597b5b4957495a975) = box11985_3_gram31_run0 :=
  box11985_3_gram31_run0_eq

def box11985_3_gram31 : Tree 12 := .close 26 0x51a7519751a4a194719491749172517221303210219792b6b2a572a5a27174bab49591a4a194917254baa9b597b5b4957495a975
private theorem box11985_3_gram31_checked : box11985_3_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram31_run (by decide +kernel)

private def box11985_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram30_right.bind (run row11985Orientation.signs 26 0x71a67695619591a451a4a1946592a172917261729562a271927121305120321021977295926591a4a194917265b9a9b597b5a975))).map Grid.toRows)
private def box11985_3_gram32_run0 : Option (Grid 12) := box11985_3_gram32_run0Rows.map Grid.ofRows
private theorem box11985_3_gram32_run0_eq : (box11985_3_gram30_right.bind (run row11985Orientation.signs 26 0x71a67695619591a451a4a1946592a172917261729562a271927121305120321021977295926591a4a194917265b9a9b597b5a975)) = box11985_3_gram32_run0 := by decide +kernel

private theorem box11985_3_gram32_run : box11985_3_gram30_right.bind (run row11985Orientation.signs 26 0x71a67695619591a451a4a1946592a172917261729562a271927121305120321021977295926591a4a194917265b9a9b597b5a975) = box11985_3_gram32_run0 :=
  box11985_3_gram32_run0_eq

def box11985_3_gram32 : Tree 12 := .close 26 0x71a67695619591a451a4a1946592a172917261729562a271927121305120321021977295926591a4a194917265b9a9b597b5a975
private theorem box11985_3_gram32_checked : box11985_3_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram32_run (by decide +kernel)

def box11985_3_gram30 : Tree 12 := .split 4 0x54baa7b5a2b5b495 5 9 (-38561404436759) box11985_3_gram31 box11985_3_gram32
private theorem box11985_3_gram30_checked : box11985_3_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram30_run box11985_3_gram30_left_eq box11985_3_gram30_right_eq box11985_3_gram31_checked box11985_3_gram32_checked

private def box11985_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram29_right.bind (run row11985Orientation.signs 2 0x74baa7b5))).map Grid.toRows)
private def box11985_3_gram33_run0 : Option (Grid 12) := box11985_3_gram33_run0Rows.map Grid.ofRows
private theorem box11985_3_gram33_run0_eq : (box11985_3_gram29_right.bind (run row11985Orientation.signs 2 0x74baa7b5)) = box11985_3_gram33_run0 := by decide +kernel

private theorem box11985_3_gram33_run : box11985_3_gram29_right.bind (run row11985Orientation.signs 2 0x74baa7b5) = box11985_3_gram33_run0 :=
  box11985_3_gram33_run0_eq

private def box11985_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram33_run0 0 0 5 9 (-38561404436759) false).map Grid.toRows)
private def box11985_3_gram33_left : Option (Grid 12) := box11985_3_gram33_leftRows.map Grid.ofRows
private theorem box11985_3_gram33_left_eq : splitChild? row11985Orientation.signs box11985_3_gram33_run0 0 0 5 9 (-38561404436759) false = box11985_3_gram33_left := by decide +kernel

private def box11985_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram33_run0 0 0 5 9 (-38561404436759) true).map Grid.toRows)
private def box11985_3_gram33_right : Option (Grid 12) := box11985_3_gram33_rightRows.map Grid.ofRows
private theorem box11985_3_gram33_right_eq : splitChild? row11985Orientation.signs box11985_3_gram33_run0 0 0 5 9 (-38561404436759) true = box11985_3_gram33_right := by decide +kernel

private def box11985_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram33_left.bind (run row11985Orientation.signs 16 0x719474a1a1947194917221303210219774a67695926591a465b9a9b597b5a975))).map Grid.toRows)
private def box11985_3_gram34_run0 : Option (Grid 12) := box11985_3_gram34_run0Rows.map Grid.ofRows
private theorem box11985_3_gram34_run0_eq : (box11985_3_gram33_left.bind (run row11985Orientation.signs 16 0x719474a1a1947194917221303210219774a67695926591a465b9a9b597b5a975)) = box11985_3_gram34_run0 := by decide +kernel

private theorem box11985_3_gram34_run : box11985_3_gram33_left.bind (run row11985Orientation.signs 16 0x719474a1a1947194917221303210219774a67695926591a465b9a9b597b5a975) = box11985_3_gram34_run0 :=
  box11985_3_gram34_run0_eq

def box11985_3_gram34 : Tree 12 := .close 16 0x719474a1a1947194917221303210219774a67695926591a465b9a9b597b5a975
private theorem box11985_3_gram34_checked : box11985_3_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram34_run (by decide +kernel)

private def box11985_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram33_right.bind (run row11985Orientation.signs 16 0x904292714271213032104297219774a642967695926591a4a19465b9a9b5a975))).map Grid.toRows)
private def box11985_3_gram35_run0 : Option (Grid 12) := box11985_3_gram35_run0Rows.map Grid.ofRows
private theorem box11985_3_gram35_run0_eq : (box11985_3_gram33_right.bind (run row11985Orientation.signs 16 0x904292714271213032104297219774a642967695926591a4a19465b9a9b5a975)) = box11985_3_gram35_run0 := by decide +kernel

private theorem box11985_3_gram35_run : box11985_3_gram33_right.bind (run row11985Orientation.signs 16 0x904292714271213032104297219774a642967695926591a4a19465b9a9b5a975) = box11985_3_gram35_run0 :=
  box11985_3_gram35_run0_eq

def box11985_3_gram35 : Tree 12 := .close 16 0x904292714271213032104297219774a642967695926591a4a19465b9a9b5a975
private theorem box11985_3_gram35_checked : box11985_3_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram35_run (by decide +kernel)

def box11985_3_gram33 : Tree 12 := .split 2 0x74baa7b5 5 9 (-38561404436759) box11985_3_gram34 box11985_3_gram35
private theorem box11985_3_gram33_checked : box11985_3_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram33_run box11985_3_gram33_left_eq box11985_3_gram33_right_eq box11985_3_gram34_checked box11985_3_gram35_checked

def box11985_3_gram29 : Tree 12 := .split 0 0x0 5 11 (-87492275760244) box11985_3_gram30 box11985_3_gram33
private theorem box11985_3_gram29_checked : box11985_3_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram29_run box11985_3_gram29_left_eq box11985_3_gram29_right_eq box11985_3_gram30_checked box11985_3_gram33_checked

def box11985_3_gram15 : Tree 12 := .split 0 0x0 5 9 (-60294543716875) box11985_3_gram16 box11985_3_gram29
private theorem box11985_3_gram15_checked : box11985_3_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_3_gram15_run box11985_3_gram15_left_eq box11985_3_gram15_right_eq box11985_3_gram16_checked box11985_3_gram29_checked

private def box11985_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram14_right.bind (run row11985Orientation.signs 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_3_gram36_run0 : Option (Grid 12) := box11985_3_gram36_run0Rows.map Grid.ofRows
private theorem box11985_3_gram36_run0_eq : (box11985_3_gram14_right.bind (run row11985Orientation.signs 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_3_gram36_run0 := by decide +kernel

private theorem box11985_3_gram36_run : box11985_3_gram14_right.bind (run row11985Orientation.signs 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_3_gram36_run0 :=
  box11985_3_gram36_run0_eq

private def box11985_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram36_run0 0 0 5 9 (-60294543716875) false).map Grid.toRows)
private def box11985_3_gram36_left : Option (Grid 12) := box11985_3_gram36_leftRows.map Grid.ofRows
private theorem box11985_3_gram36_left_eq : splitChild? row11985Orientation.signs box11985_3_gram36_run0 0 0 5 9 (-60294543716875) false = box11985_3_gram36_left := by decide +kernel

private def box11985_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_3_gram36_run0 0 0 5 9 (-60294543716875) true).map Grid.toRows)
private def box11985_3_gram36_right : Option (Grid 12) := box11985_3_gram36_rightRows.map Grid.ofRows
private theorem box11985_3_gram36_right_eq : splitChild? row11985Orientation.signs box11985_3_gram36_run0 0 0 5 9 (-60294543716875) true = box11985_3_gram36_right := by decide +kernel

private def box11985_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram36_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495))).map Grid.toRows)
private def box11985_3_gram37_run0 : Option (Grid 12) := box11985_3_gram37_run0Rows.map Grid.ofRows
private theorem box11985_3_gram37_run0_eq : (box11985_3_gram36_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495)) = box11985_3_gram37_run0 := by decide +kernel

private theorem box11985_3_gram37_run : box11985_3_gram36_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495) = box11985_3_gram37_run0 :=
  box11985_3_gram37_run0_eq

def box11985_3_gram37 : Tree 12 := .close 6 0x31202197917474ba97b5b495
private theorem box11985_3_gram37_checked : box11985_3_gram37.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box11985_3_gram37_run (by decide +kernel)

private def box11985_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_3_gram36_right.bind (run row11985Orientation.signs 18 0x904292714271213032104297219774a64296927676b591a4a19465b9b5a7a9b5a7b5a975))).map Grid.toRows)
private def box11985_3_gram38_run0 : Option (Grid 12) := box11985_3_gram38_run0Rows.map Grid.ofRows
private theorem box11985_3_gram38_run0_eq : (box11985_3_gram36_right.bind (run row11985Orientation.signs 18 0x904292714271213032104297219774a64296927676b591a4a19465b9b5a7a9b5a7b5a975)) = box11985_3_gram38_run0 := by decide +kernel

private theorem box11985_3_gram38_run : box11985_3_gram36_right.bind (run row11985Orientation.signs 18 0x904292714271213032104297219774a64296927676b591a4a19465b9b5a7a9b5a7b5a975) = box11985_3_gram38_run0 :=
  box11985_3_gram38_run0_eq

def box11985_3_gram38 : Tree 12 := .close 18 0x904292714271213032104297219774a64296927676b591a4a19465b9b5a7a9b5a7b5a975
private theorem box11985_3_gram38_checked : box11985_3_gram38.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box11985_3_gram38_run (by decide +kernel)

def box11985_3_gram36 : Tree 12 := .split 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5 5 9 (-60294543716875) box11985_3_gram37 box11985_3_gram38
private theorem box11985_3_gram36_checked : box11985_3_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram36_run box11985_3_gram36_left_eq box11985_3_gram36_right_eq box11985_3_gram37_checked box11985_3_gram38_checked

def box11985_3_gram14 : Tree 12 := .split 0 0x0 5 11 (-63937605559043) box11985_3_gram15 box11985_3_gram36
private theorem box11985_3_gram14_checked : box11985_3_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram14_run box11985_3_gram14_left_eq box11985_3_gram14_right_eq box11985_3_gram15_checked box11985_3_gram36_checked

def box11985_3_gram10 : Tree 12 := .split 0 0x0 5 9 (-103760822277108) box11985_3_gram11 box11985_3_gram14
private theorem box11985_3_gram10_checked : box11985_3_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_3_gram10_run box11985_3_gram10_left_eq box11985_3_gram10_right_eq box11985_3_gram11_checked box11985_3_gram14_checked

def box11985_3_gram0 : Tree 12 := .split 6 0x4296213092b6b27693723270 5 11 (-111046945961444) box11985_3_gram1 box11985_3_gram10
private theorem box11985_3_gram0_checked : box11985_3_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_3_start = true :=
  Tree.checkToFrom_split_eq box11985_3_gram0_run box11985_3_gram0_left_eq box11985_3_gram0_right_eq box11985_3_gram1_checked box11985_3_gram10_checked

def box11985_3 : CoherenceTree 12 := .box box11985_3_gram0

theorem box11985_3_checked : box11985_3.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11985_3_gram0)
    box11985_3_start_eq box11985_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
