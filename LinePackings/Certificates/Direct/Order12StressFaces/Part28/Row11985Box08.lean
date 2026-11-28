module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11985_8_start : Option (Grid 12) := box11985_8_startRows.map Grid.ofRows
private theorem box11985_8_start_eq : (some (angleStart row11985Pattern row11985Cuts (206743370393976, 207112806300908))) = box11985_8_start := by decide +kernel

private def box11985_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_start.bind (run row11985Orientation.signs 6 0x21303270a3b842a6b3726372))).map Grid.toRows)
private def box11985_8_gram0_run0 : Option (Grid 12) := box11985_8_gram0_run0Rows.map Grid.ofRows
private theorem box11985_8_gram0_run0_eq : (box11985_8_start.bind (run row11985Orientation.signs 6 0x21303270a3b842a6b3726372)) = box11985_8_gram0_run0 := by decide +kernel

private theorem box11985_8_gram0_run : box11985_8_start.bind (run row11985Orientation.signs 6 0x21303270a3b842a6b3726372) = box11985_8_gram0_run0 :=
  box11985_8_gram0_run0_eq

private def box11985_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram0_run0 0 0 5 11 (-114671920349500) false).map Grid.toRows)
private def box11985_8_gram0_left : Option (Grid 12) := box11985_8_gram0_leftRows.map Grid.ofRows
private theorem box11985_8_gram0_left_eq : splitChild? row11985Orientation.signs box11985_8_gram0_run0 0 0 5 11 (-114671920349500) false = box11985_8_gram0_left := by decide +kernel

private def box11985_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram0_run0 0 0 5 11 (-114671920349500) true).map Grid.toRows)
private def box11985_8_gram0_right : Option (Grid 12) := box11985_8_gram0_rightRows.map Grid.ofRows
private theorem box11985_8_gram0_right_eq : splitChild? row11985Orientation.signs box11985_8_gram0_run0 0 0 5 11 (-114671920349500) true = box11985_8_gram0_right := by decide +kernel

private def box11985_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram0_left.bind (run row11985Orientation.signs 4 0x53b892b6b296b495))).map Grid.toRows)
private def box11985_8_gram1_run0 : Option (Grid 12) := box11985_8_gram1_run0Rows.map Grid.ofRows
private theorem box11985_8_gram1_run0_eq : (box11985_8_gram0_left.bind (run row11985Orientation.signs 4 0x53b892b6b296b495)) = box11985_8_gram1_run0 := by decide +kernel

private theorem box11985_8_gram1_run : box11985_8_gram0_left.bind (run row11985Orientation.signs 4 0x53b892b6b296b495) = box11985_8_gram1_run0 :=
  box11985_8_gram1_run0_eq

private def box11985_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram1_run0 0 0 5 9 (-69859028555041) false).map Grid.toRows)
private def box11985_8_gram1_left : Option (Grid 12) := box11985_8_gram1_leftRows.map Grid.ofRows
private theorem box11985_8_gram1_left_eq : splitChild? row11985Orientation.signs box11985_8_gram1_run0 0 0 5 9 (-69859028555041) false = box11985_8_gram1_left := by decide +kernel

private def box11985_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram1_run0 0 0 5 9 (-69859028555041) true).map Grid.toRows)
private def box11985_8_gram1_right : Option (Grid 12) := box11985_8_gram1_rightRows.map Grid.ofRows
private theorem box11985_8_gram1_right_eq : splitChild? row11985Orientation.signs box11985_8_gram1_run0 0 0 5 9 (-69859028555041) true = box11985_8_gram1_right := by decide +kernel

private def box11985_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_8_gram2_run0 : Option (Grid 12) := box11985_8_gram2_run0Rows.map Grid.ofRows
private theorem box11985_8_gram2_run0_eq : (box11985_8_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_8_gram2_run0 := by decide +kernel

private theorem box11985_8_gram2_run : box11985_8_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_8_gram2_run0 :=
  box11985_8_gram2_run0_eq

def box11985_8_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_8_gram2_checked : box11985_8_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram2_run (by decide +kernel)

private def box11985_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram1_right.bind (run row11985Orientation.signs 6 0x875354ba53b7b596869565b9))).map Grid.toRows)
private def box11985_8_gram3_run0 : Option (Grid 12) := box11985_8_gram3_run0Rows.map Grid.ofRows
private theorem box11985_8_gram3_run0_eq : (box11985_8_gram1_right.bind (run row11985Orientation.signs 6 0x875354ba53b7b596869565b9)) = box11985_8_gram3_run0 := by decide +kernel

private theorem box11985_8_gram3_run : box11985_8_gram1_right.bind (run row11985Orientation.signs 6 0x875354ba53b7b596869565b9) = box11985_8_gram3_run0 :=
  box11985_8_gram3_run0_eq

private def box11985_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram3_run0 0 0 5 11 (-150463647849562) false).map Grid.toRows)
private def box11985_8_gram3_left : Option (Grid 12) := box11985_8_gram3_leftRows.map Grid.ofRows
private theorem box11985_8_gram3_left_eq : splitChild? row11985Orientation.signs box11985_8_gram3_run0 0 0 5 11 (-150463647849562) false = box11985_8_gram3_left := by decide +kernel

private def box11985_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram3_run0 0 0 5 11 (-150463647849562) true).map Grid.toRows)
private def box11985_8_gram3_right : Option (Grid 12) := box11985_8_gram3_rightRows.map Grid.ofRows
private theorem box11985_8_gram3_right_eq : splitChild? row11985Orientation.signs box11985_8_gram3_run0 0 0 5 11 (-150463647849562) true = box11985_8_gram3_right := by decide +kernel

private def box11985_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_8_gram4_run0 : Option (Grid 12) := box11985_8_gram4_run0Rows.map Grid.ofRows
private theorem box11985_8_gram4_run0_eq : (box11985_8_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_8_gram4_run0 := by decide +kernel

private theorem box11985_8_gram4_run : box11985_8_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_8_gram4_run0 :=
  box11985_8_gram4_run0_eq

def box11985_8_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_8_gram4_checked : box11985_8_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram4_run (by decide +kernel)

private def box11985_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram3_right.bind (run row11985Orientation.signs 8 0x403143a663a83285a37574baa7b582b5))).map Grid.toRows)
private def box11985_8_gram5_run0 : Option (Grid 12) := box11985_8_gram5_run0Rows.map Grid.ofRows
private theorem box11985_8_gram5_run0_eq : (box11985_8_gram3_right.bind (run row11985Orientation.signs 8 0x403143a663a83285a37574baa7b582b5)) = box11985_8_gram5_run0 := by decide +kernel

private theorem box11985_8_gram5_run : box11985_8_gram3_right.bind (run row11985Orientation.signs 8 0x403143a663a83285a37574baa7b582b5) = box11985_8_gram5_run0 :=
  box11985_8_gram5_run0_eq

private def box11985_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram5_run0 0 0 5 9 (-46045031476567) false).map Grid.toRows)
private def box11985_8_gram5_left : Option (Grid 12) := box11985_8_gram5_leftRows.map Grid.ofRows
private theorem box11985_8_gram5_left_eq : splitChild? row11985Orientation.signs box11985_8_gram5_run0 0 0 5 9 (-46045031476567) false = box11985_8_gram5_left := by decide +kernel

private def box11985_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram5_run0 0 0 5 9 (-46045031476567) true).map Grid.toRows)
private def box11985_8_gram5_right : Option (Grid 12) := box11985_8_gram5_rightRows.map Grid.ofRows
private theorem box11985_8_gram5_right_eq : splitChild? row11985Orientation.signs box11985_8_gram5_run0 0 0 5 9 (-46045031476567) true = box11985_8_gram5_right := by decide +kernel

private def box11985_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram5_left.bind (run row11985Orientation.signs 22 0x40314310439540656054937250424031432054ba65b942b992b643a6b29692b5b49563959385937540314310))).map Grid.toRows)
private def box11985_8_gram6_run0 : Option (Grid 12) := box11985_8_gram6_run0Rows.map Grid.ofRows
private theorem box11985_8_gram6_run0_eq : (box11985_8_gram5_left.bind (run row11985Orientation.signs 22 0x40314310439540656054937250424031432054ba65b942b992b643a6b29692b5b49563959385937540314310)) = box11985_8_gram6_run0 := by decide +kernel

private theorem box11985_8_gram6_run : box11985_8_gram5_left.bind (run row11985Orientation.signs 22 0x40314310439540656054937250424031432054ba65b942b992b643a6b29692b5b49563959385937540314310) = box11985_8_gram6_run0 :=
  box11985_8_gram6_run0_eq

def box11985_8_gram6 : Tree 12 := .close 22 0x40314310439540656054937250424031432054ba65b942b992b643a6b29692b5b49563959385937540314310
private theorem box11985_8_gram6_checked : box11985_8_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram6_run (by decide +kernel)

private def box11985_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram5_right.bind (run row11985Orientation.signs 20 0x509490749064605474835043703240314310439593724031431043a6879584957495639593859085))).map Grid.toRows)
private def box11985_8_gram7_run0 : Option (Grid 12) := box11985_8_gram7_run0Rows.map Grid.ofRows
private theorem box11985_8_gram7_run0_eq : (box11985_8_gram5_right.bind (run row11985Orientation.signs 20 0x509490749064605474835043703240314310439593724031431043a6879584957495639593859085)) = box11985_8_gram7_run0 := by decide +kernel

private theorem box11985_8_gram7_run : box11985_8_gram5_right.bind (run row11985Orientation.signs 20 0x509490749064605474835043703240314310439593724031431043a6879584957495639593859085) = box11985_8_gram7_run0 :=
  box11985_8_gram7_run0_eq

def box11985_8_gram7 : Tree 12 := .close 20 0x509490749064605474835043703240314310439593724031431043a6879584957495639593859085
private theorem box11985_8_gram7_checked : box11985_8_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram7_run (by decide +kernel)

def box11985_8_gram5 : Tree 12 := .split 8 0x403143a663a83285a37574baa7b582b5 5 9 (-46045031476567) box11985_8_gram6 box11985_8_gram7
private theorem box11985_8_gram5_checked : box11985_8_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram5_run box11985_8_gram5_left_eq box11985_8_gram5_right_eq box11985_8_gram6_checked box11985_8_gram7_checked

def box11985_8_gram3 : Tree 12 := .split 6 0x875354ba53b7b596869565b9 5 11 (-150463647849562) box11985_8_gram4 box11985_8_gram5
private theorem box11985_8_gram3_checked : box11985_8_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram3_run box11985_8_gram3_left_eq box11985_8_gram3_right_eq box11985_8_gram4_checked box11985_8_gram5_checked

def box11985_8_gram1 : Tree 12 := .split 4 0x53b892b6b296b495 5 9 (-69859028555041) box11985_8_gram2 box11985_8_gram3
private theorem box11985_8_gram1_checked : box11985_8_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram1_run box11985_8_gram1_left_eq box11985_8_gram1_right_eq box11985_8_gram2_checked box11985_8_gram3_checked

private theorem box11985_8_gram8_run : box11985_8_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_8_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_8_gram0_right

private def box11985_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram0_right 0 0 5 9 (-104340977294766) false).map Grid.toRows)
private def box11985_8_gram8_left : Option (Grid 12) := box11985_8_gram8_leftRows.map Grid.ofRows
private theorem box11985_8_gram8_left_eq : splitChild? row11985Orientation.signs box11985_8_gram0_right 0 0 5 9 (-104340977294766) false = box11985_8_gram8_left := by decide +kernel

private def box11985_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram0_right 0 0 5 9 (-104340977294766) true).map Grid.toRows)
private def box11985_8_gram8_right : Option (Grid 12) := box11985_8_gram8_rightRows.map Grid.ofRows
private theorem box11985_8_gram8_right_eq : splitChild? row11985Orientation.signs box11985_8_gram0_right 0 0 5 9 (-104340977294766) true = box11985_8_gram8_right := by decide +kernel

private def box11985_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram8_left.bind (run row11985Orientation.signs 2 0xb4957495))).map Grid.toRows)
private def box11985_8_gram9_run0 : Option (Grid 12) := box11985_8_gram9_run0Rows.map Grid.ofRows
private theorem box11985_8_gram9_run0_eq : (box11985_8_gram8_left.bind (run row11985Orientation.signs 2 0xb4957495)) = box11985_8_gram9_run0 := by decide +kernel

private theorem box11985_8_gram9_run : box11985_8_gram8_left.bind (run row11985Orientation.signs 2 0xb4957495) = box11985_8_gram9_run0 :=
  box11985_8_gram9_run0_eq

private def box11985_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram9_run0 0 0 5 11 (-68451477373796) false).map Grid.toRows)
private def box11985_8_gram9_left : Option (Grid 12) := box11985_8_gram9_leftRows.map Grid.ofRows
private theorem box11985_8_gram9_left_eq : splitChild? row11985Orientation.signs box11985_8_gram9_run0 0 0 5 11 (-68451477373796) false = box11985_8_gram9_left := by decide +kernel

private def box11985_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram9_run0 0 0 5 11 (-68451477373796) true).map Grid.toRows)
private def box11985_8_gram9_right : Option (Grid 12) := box11985_8_gram9_rightRows.map Grid.ofRows
private theorem box11985_8_gram9_right_eq : splitChild? row11985Orientation.signs box11985_8_gram9_run0 0 0 5 11 (-68451477373796) true = box11985_8_gram9_right := by decide +kernel

private def box11985_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram9_left.bind (run row11985Orientation.signs 20 0x72412130321074ba42b921b8b296a7b58295b19495b2b172917292b6b296b19492b6b29692b5b495))).map Grid.toRows)
private def box11985_8_gram10_run0 : Option (Grid 12) := box11985_8_gram10_run0Rows.map Grid.ofRows
private theorem box11985_8_gram10_run0_eq : (box11985_8_gram9_left.bind (run row11985Orientation.signs 20 0x72412130321074ba42b921b8b296a7b58295b19495b2b172917292b6b296b19492b6b29692b5b495)) = box11985_8_gram10_run0 := by decide +kernel

private theorem box11985_8_gram10_run : box11985_8_gram9_left.bind (run row11985Orientation.signs 20 0x72412130321074ba42b921b8b296a7b58295b19495b2b172917292b6b296b19492b6b29692b5b495) = box11985_8_gram10_run0 :=
  box11985_8_gram10_run0_eq

def box11985_8_gram10 : Tree 12 := .close 20 0x72412130321074ba42b921b8b296a7b58295b19495b2b172917292b6b296b19492b6b29692b5b495
private theorem box11985_8_gram10_checked : box11985_8_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram10_run (by decide +kernel)

private def box11985_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram9_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5))).map Grid.toRows)
private def box11985_8_gram11_run0 : Option (Grid 12) := box11985_8_gram11_run0Rows.map Grid.ofRows
private theorem box11985_8_gram11_run0_eq : (box11985_8_gram9_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5)) = box11985_8_gram11_run0 := by decide +kernel

private theorem box11985_8_gram11_run : box11985_8_gram9_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5) = box11985_8_gram11_run0 :=
  box11985_8_gram11_run0_eq

def box11985_8_gram11 : Tree 12 := .close 9 0x3120219792b6b29692b5917474bab5a7a7b5
private theorem box11985_8_gram11_checked : box11985_8_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram11_run (by decide +kernel)

def box11985_8_gram9 : Tree 12 := .split 2 0xb4957495 5 11 (-68451477373796) box11985_8_gram10 box11985_8_gram11
private theorem box11985_8_gram9_checked : box11985_8_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram9_run box11985_8_gram9_left_eq box11985_8_gram9_right_eq box11985_8_gram10_checked box11985_8_gram11_checked

private theorem box11985_8_gram12_run : box11985_8_gram8_right.bind (run row11985Orientation.signs 0 0x0) = box11985_8_gram8_right :=
  run_from_zero row11985Orientation.signs 0 box11985_8_gram8_right

private def box11985_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram8_right 0 0 5 11 (-68451477373796) false).map Grid.toRows)
private def box11985_8_gram12_left : Option (Grid 12) := box11985_8_gram12_leftRows.map Grid.ofRows
private theorem box11985_8_gram12_left_eq : splitChild? row11985Orientation.signs box11985_8_gram8_right 0 0 5 11 (-68451477373796) false = box11985_8_gram12_left := by decide +kernel

private def box11985_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram8_right 0 0 5 11 (-68451477373796) true).map Grid.toRows)
private def box11985_8_gram12_right : Option (Grid 12) := box11985_8_gram12_rightRows.map Grid.ofRows
private theorem box11985_8_gram12_right_eq : splitChild? row11985Orientation.signs box11985_8_gram8_right 0 0 5 11 (-68451477373796) true = box11985_8_gram12_right := by decide +kernel

private theorem box11985_8_gram13_run : box11985_8_gram12_left.bind (run row11985Orientation.signs 0 0x0) = box11985_8_gram12_left :=
  run_from_zero row11985Orientation.signs 0 box11985_8_gram12_left

private def box11985_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram12_left 0 0 5 9 (-63286005846429) false).map Grid.toRows)
private def box11985_8_gram13_left : Option (Grid 12) := box11985_8_gram13_leftRows.map Grid.ofRows
private theorem box11985_8_gram13_left_eq : splitChild? row11985Orientation.signs box11985_8_gram12_left 0 0 5 9 (-63286005846429) false = box11985_8_gram13_left := by decide +kernel

private def box11985_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram12_left 0 0 5 9 (-63286005846429) true).map Grid.toRows)
private def box11985_8_gram13_right : Option (Grid 12) := box11985_8_gram13_rightRows.map Grid.ofRows
private theorem box11985_8_gram13_right_eq : splitChild? row11985Orientation.signs box11985_8_gram12_left 0 0 5 9 (-63286005846429) true = box11985_8_gram13_right := by decide +kernel

private theorem box11985_8_gram14_run : box11985_8_gram13_left.bind (run row11985Orientation.signs 0 0x0) = box11985_8_gram13_left :=
  run_from_zero row11985Orientation.signs 0 box11985_8_gram13_left

private def box11985_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram13_left 0 0 5 11 (-91561698861648) false).map Grid.toRows)
private def box11985_8_gram14_left : Option (Grid 12) := box11985_8_gram14_leftRows.map Grid.ofRows
private theorem box11985_8_gram14_left_eq : splitChild? row11985Orientation.signs box11985_8_gram13_left 0 0 5 11 (-91561698861648) false = box11985_8_gram14_left := by decide +kernel

private def box11985_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram13_left 0 0 5 11 (-91561698861648) true).map Grid.toRows)
private def box11985_8_gram14_right : Option (Grid 12) := box11985_8_gram14_rightRows.map Grid.ofRows
private theorem box11985_8_gram14_right_eq : splitChild? row11985Orientation.signs box11985_8_gram13_left 0 0 5 11 (-91561698861648) true = box11985_8_gram14_right := by decide +kernel

private def box11985_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram14_left.bind (run row11985Orientation.signs 13 0x92b6b29692b6b29674ba54ba53b853b792b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_8_gram15_run0 : Option (Grid 12) := box11985_8_gram15_run0Rows.map Grid.ofRows
private theorem box11985_8_gram15_run0_eq : (box11985_8_gram14_left.bind (run row11985Orientation.signs 13 0x92b6b29692b6b29674ba54ba53b853b792b6b296a7b592b5b495)) = box11985_8_gram15_run0 := by decide +kernel

private theorem box11985_8_gram15_run : box11985_8_gram14_left.bind (run row11985Orientation.signs 13 0x92b6b29692b6b29674ba54ba53b853b792b6b296a7b592b5b495) = box11985_8_gram15_run0 :=
  box11985_8_gram15_run0_eq

private def box11985_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram15_run0 0 0 5 9 (-83813491570598) false).map Grid.toRows)
private def box11985_8_gram15_left : Option (Grid 12) := box11985_8_gram15_leftRows.map Grid.ofRows
private theorem box11985_8_gram15_left_eq : splitChild? row11985Orientation.signs box11985_8_gram15_run0 0 0 5 9 (-83813491570598) false = box11985_8_gram15_left := by decide +kernel

private def box11985_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram15_run0 0 0 5 9 (-83813491570598) true).map Grid.toRows)
private def box11985_8_gram15_right : Option (Grid 12) := box11985_8_gram15_rightRows.map Grid.ofRows
private theorem box11985_8_gram15_right_eq : splitChild? row11985Orientation.signs box11985_8_gram15_run0 0 0 5 9 (-83813491570598) true = box11985_8_gram15_right := by decide +kernel

private def box11985_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram15_left.bind (run row11985Orientation.signs 7 0xb572724142b992b6b29692b5b495))).map Grid.toRows)
private def box11985_8_gram16_run0 : Option (Grid 12) := box11985_8_gram16_run0Rows.map Grid.ofRows
private theorem box11985_8_gram16_run0_eq : (box11985_8_gram15_left.bind (run row11985Orientation.signs 7 0xb572724142b992b6b29692b5b495)) = box11985_8_gram16_run0 := by decide +kernel

private theorem box11985_8_gram16_run : box11985_8_gram15_left.bind (run row11985Orientation.signs 7 0xb572724142b992b6b29692b5b495) = box11985_8_gram16_run0 :=
  box11985_8_gram16_run0_eq

def box11985_8_gram16 : Tree 12 := .close 7 0xb572724142b992b6b29692b5b495
private theorem box11985_8_gram16_checked : box11985_8_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram16_run (by decide +kernel)

private def box11985_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram15_right.bind (run row11985Orientation.signs 3 0x76b274958295))).map Grid.toRows)
private def box11985_8_gram17_run0 : Option (Grid 12) := box11985_8_gram17_run0Rows.map Grid.ofRows
private theorem box11985_8_gram17_run0_eq : (box11985_8_gram15_right.bind (run row11985Orientation.signs 3 0x76b274958295)) = box11985_8_gram17_run0 := by decide +kernel

private theorem box11985_8_gram17_run : box11985_8_gram15_right.bind (run row11985Orientation.signs 3 0x76b274958295) = box11985_8_gram17_run0 :=
  box11985_8_gram17_run0_eq

private def box11985_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram17_run0 0 0 5 11 (-103116809605574) false).map Grid.toRows)
private def box11985_8_gram17_left : Option (Grid 12) := box11985_8_gram17_leftRows.map Grid.ofRows
private theorem box11985_8_gram17_left_eq : splitChild? row11985Orientation.signs box11985_8_gram17_run0 0 0 5 11 (-103116809605574) false = box11985_8_gram17_left := by decide +kernel

private def box11985_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram17_run0 0 0 5 11 (-103116809605574) true).map Grid.toRows)
private def box11985_8_gram17_right : Option (Grid 12) := box11985_8_gram17_rightRows.map Grid.ofRows
private theorem box11985_8_gram17_right_eq : splitChild? row11985Orientation.signs box11985_8_gram17_run0 0 0 5 11 (-103116809605574) true = box11985_8_gram17_right := by decide +kernel

private def box11985_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram17_left.bind (run row11985Orientation.signs 16 0x7241213042b932b8429792b674a6b296a7b597b592b582b572b5b495b285b375))).map Grid.toRows)
private def box11985_8_gram18_run0 : Option (Grid 12) := box11985_8_gram18_run0Rows.map Grid.ofRows
private theorem box11985_8_gram18_run0_eq : (box11985_8_gram17_left.bind (run row11985Orientation.signs 16 0x7241213042b932b8429792b674a6b296a7b597b592b582b572b5b495b285b375)) = box11985_8_gram18_run0 := by decide +kernel

private theorem box11985_8_gram18_run : box11985_8_gram17_left.bind (run row11985Orientation.signs 16 0x7241213042b932b8429792b674a6b296a7b597b592b582b572b5b495b285b375) = box11985_8_gram18_run0 :=
  box11985_8_gram18_run0_eq

def box11985_8_gram18 : Tree 12 := .close 16 0x7241213042b932b8429792b674a6b296a7b597b592b582b572b5b495b285b375
private theorem box11985_8_gram18_checked : box11985_8_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram18_run (by decide +kernel)

private def box11985_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram17_right.bind (run row11985Orientation.signs 7 0x71949174917274baa7b597b5b495))).map Grid.toRows)
private def box11985_8_gram19_run0 : Option (Grid 12) := box11985_8_gram19_run0Rows.map Grid.ofRows
private theorem box11985_8_gram19_run0_eq : (box11985_8_gram17_right.bind (run row11985Orientation.signs 7 0x71949174917274baa7b597b5b495)) = box11985_8_gram19_run0 := by decide +kernel

private theorem box11985_8_gram19_run : box11985_8_gram17_right.bind (run row11985Orientation.signs 7 0x71949174917274baa7b597b5b495) = box11985_8_gram19_run0 :=
  box11985_8_gram19_run0_eq

def box11985_8_gram19 : Tree 12 := .close 7 0x71949174917274baa7b597b5b495
private theorem box11985_8_gram19_checked : box11985_8_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram19_run (by decide +kernel)

def box11985_8_gram17 : Tree 12 := .split 3 0x76b274958295 5 11 (-103116809605574) box11985_8_gram18 box11985_8_gram19
private theorem box11985_8_gram17_checked : box11985_8_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram17_run box11985_8_gram17_left_eq box11985_8_gram17_right_eq box11985_8_gram18_checked box11985_8_gram19_checked

def box11985_8_gram15 : Tree 12 := .split 13 0x92b6b29692b6b29674ba54ba53b853b792b6b296a7b592b5b495 5 9 (-83813491570598) box11985_8_gram16 box11985_8_gram17
private theorem box11985_8_gram15_checked : box11985_8_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram15_run box11985_8_gram15_left_eq box11985_8_gram15_right_eq box11985_8_gram16_checked box11985_8_gram17_checked

private def box11985_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram14_right.bind (run row11985Orientation.signs 2 0x87baa7b5))).map Grid.toRows)
private def box11985_8_gram20_run0 : Option (Grid 12) := box11985_8_gram20_run0Rows.map Grid.ofRows
private theorem box11985_8_gram20_run0_eq : (box11985_8_gram14_right.bind (run row11985Orientation.signs 2 0x87baa7b5)) = box11985_8_gram20_run0 := by decide +kernel

private theorem box11985_8_gram20_run : box11985_8_gram14_right.bind (run row11985Orientation.signs 2 0x87baa7b5) = box11985_8_gram20_run0 :=
  box11985_8_gram20_run0_eq

private def box11985_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram20_run0 0 0 5 9 (-83813491570598) false).map Grid.toRows)
private def box11985_8_gram20_left : Option (Grid 12) := box11985_8_gram20_leftRows.map Grid.ofRows
private theorem box11985_8_gram20_left_eq : splitChild? row11985Orientation.signs box11985_8_gram20_run0 0 0 5 9 (-83813491570598) false = box11985_8_gram20_left := by decide +kernel

private def box11985_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram20_run0 0 0 5 9 (-83813491570598) true).map Grid.toRows)
private def box11985_8_gram20_right : Option (Grid 12) := box11985_8_gram20_rightRows.map Grid.ofRows
private theorem box11985_8_gram20_right_eq : splitChild? row11985Orientation.signs box11985_8_gram20_run0 0 0 5 9 (-83813491570598) true = box11985_8_gram20_right := by decide +kernel

private def box11985_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram20_left.bind (run row11985Orientation.signs 14 0xb197b296a285b194917292b6b296829592b6b29692b6b29692b5b495))).map Grid.toRows)
private def box11985_8_gram21_run0 : Option (Grid 12) := box11985_8_gram21_run0Rows.map Grid.ofRows
private theorem box11985_8_gram21_run0_eq : (box11985_8_gram20_left.bind (run row11985Orientation.signs 14 0xb197b296a285b194917292b6b296829592b6b29692b6b29692b5b495)) = box11985_8_gram21_run0 := by decide +kernel

private theorem box11985_8_gram21_run : box11985_8_gram20_left.bind (run row11985Orientation.signs 14 0xb197b296a285b194917292b6b296829592b6b29692b6b29692b5b495) = box11985_8_gram21_run0 :=
  box11985_8_gram21_run0_eq

private def box11985_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram21_run0 0 0 5 11 (-80006588117722) false).map Grid.toRows)
private def box11985_8_gram21_left : Option (Grid 12) := box11985_8_gram21_leftRows.map Grid.ofRows
private theorem box11985_8_gram21_left_eq : splitChild? row11985Orientation.signs box11985_8_gram21_run0 0 0 5 11 (-80006588117722) false = box11985_8_gram21_left := by decide +kernel

private def box11985_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram21_run0 0 0 5 11 (-80006588117722) true).map Grid.toRows)
private def box11985_8_gram21_right : Option (Grid 12) := box11985_8_gram21_rightRows.map Grid.ofRows
private theorem box11985_8_gram21_right_eq : splitChild? row11985Orientation.signs box11985_8_gram21_run0 0 0 5 11 (-80006588117722) true = box11985_8_gram21_right := by decide +kernel

private def box11985_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram21_left.bind (run row11985Orientation.signs 24 0x72412130321042b921b84297b29672a58295b194718381b2b172917274ba92b6b296a7b587b5a2b592b572b5b895b495))).map Grid.toRows)
private def box11985_8_gram22_run0 : Option (Grid 12) := box11985_8_gram22_run0Rows.map Grid.ofRows
private theorem box11985_8_gram22_run0_eq : (box11985_8_gram21_left.bind (run row11985Orientation.signs 24 0x72412130321042b921b84297b29672a58295b194718381b2b172917274ba92b6b296a7b587b5a2b592b572b5b895b495)) = box11985_8_gram22_run0 := by decide +kernel

private theorem box11985_8_gram22_run : box11985_8_gram21_left.bind (run row11985Orientation.signs 24 0x72412130321042b921b84297b29672a58295b194718381b2b172917274ba92b6b296a7b587b5a2b592b572b5b895b495) = box11985_8_gram22_run0 :=
  box11985_8_gram22_run0_eq

def box11985_8_gram22 : Tree 12 := .close 24 0x72412130321042b921b84297b29672a58295b194718381b2b172917274ba92b6b296a7b587b5a2b592b572b5b895b495
private theorem box11985_8_gram22_checked : box11985_8_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram22_run (by decide +kernel)

private def box11985_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram21_right.bind (run row11985Orientation.signs 6 0x31202197917474baa7b597b5))).map Grid.toRows)
private def box11985_8_gram23_run0 : Option (Grid 12) := box11985_8_gram23_run0Rows.map Grid.ofRows
private theorem box11985_8_gram23_run0_eq : (box11985_8_gram21_right.bind (run row11985Orientation.signs 6 0x31202197917474baa7b597b5)) = box11985_8_gram23_run0 := by decide +kernel

private theorem box11985_8_gram23_run : box11985_8_gram21_right.bind (run row11985Orientation.signs 6 0x31202197917474baa7b597b5) = box11985_8_gram23_run0 :=
  box11985_8_gram23_run0_eq

def box11985_8_gram23 : Tree 12 := .close 6 0x31202197917474baa7b597b5
private theorem box11985_8_gram23_checked : box11985_8_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram23_run (by decide +kernel)

def box11985_8_gram21 : Tree 12 := .split 14 0xb197b296a285b194917292b6b296829592b6b29692b6b29692b5b495 5 11 (-80006588117722) box11985_8_gram22 box11985_8_gram23
private theorem box11985_8_gram21_checked : box11985_8_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram21_run box11985_8_gram21_left_eq box11985_8_gram21_right_eq box11985_8_gram22_checked box11985_8_gram23_checked

private def box11985_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram20_right.bind (run row11985Orientation.signs 6 0x92b6b285829592b6b285a975))).map Grid.toRows)
private def box11985_8_gram24_run0 : Option (Grid 12) := box11985_8_gram24_run0Rows.map Grid.ofRows
private theorem box11985_8_gram24_run0_eq : (box11985_8_gram20_right.bind (run row11985Orientation.signs 6 0x92b6b285829592b6b285a975)) = box11985_8_gram24_run0 := by decide +kernel

private theorem box11985_8_gram24_run : box11985_8_gram20_right.bind (run row11985Orientation.signs 6 0x92b6b285829592b6b285a975) = box11985_8_gram24_run0 :=
  box11985_8_gram24_run0_eq

private def box11985_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram24_run0 0 0 5 11 (-80006588117722) false).map Grid.toRows)
private def box11985_8_gram24_left : Option (Grid 12) := box11985_8_gram24_leftRows.map Grid.ofRows
private theorem box11985_8_gram24_left_eq : splitChild? row11985Orientation.signs box11985_8_gram24_run0 0 0 5 11 (-80006588117722) false = box11985_8_gram24_left := by decide +kernel

private def box11985_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram24_run0 0 0 5 11 (-80006588117722) true).map Grid.toRows)
private def box11985_8_gram24_right : Option (Grid 12) := box11985_8_gram24_rightRows.map Grid.ofRows
private theorem box11985_8_gram24_right_eq : splitChild? row11985Orientation.signs box11985_8_gram24_run0 0 0 5 11 (-80006588117722) true = box11985_8_gram24_right := by decide +kernel

private def box11985_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram24_left.bind (run row11985Orientation.signs 17 0x974174ba91a7a197b495a1947194917274ba54ba92b6b296a9b5a7b597b592b5b495))).map Grid.toRows)
private def box11985_8_gram25_run0 : Option (Grid 12) := box11985_8_gram25_run0Rows.map Grid.ofRows
private theorem box11985_8_gram25_run0_eq : (box11985_8_gram24_left.bind (run row11985Orientation.signs 17 0x974174ba91a7a197b495a1947194917274ba54ba92b6b296a9b5a7b597b592b5b495)) = box11985_8_gram25_run0 := by decide +kernel

private theorem box11985_8_gram25_run : box11985_8_gram24_left.bind (run row11985Orientation.signs 17 0x974174ba91a7a197b495a1947194917274ba54ba92b6b296a9b5a7b597b592b5b495) = box11985_8_gram25_run0 :=
  box11985_8_gram25_run0_eq

def box11985_8_gram25 : Tree 12 := .close 17 0x974174ba91a7a197b495a1947194917274ba54ba92b6b296a9b5a7b597b592b5b495
private theorem box11985_8_gram25_checked : box11985_8_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram25_run (by decide +kernel)

private def box11985_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram24_right.bind (run row11985Orientation.signs 14 0x974191a7a197a19471949172926591a474ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_8_gram26_run0 : Option (Grid 12) := box11985_8_gram26_run0Rows.map Grid.ofRows
private theorem box11985_8_gram26_run0_eq : (box11985_8_gram24_right.bind (run row11985Orientation.signs 14 0x974191a7a197a19471949172926591a474ba65b9b4a9a9b5a7b597b5)) = box11985_8_gram26_run0 := by decide +kernel

private theorem box11985_8_gram26_run : box11985_8_gram24_right.bind (run row11985Orientation.signs 14 0x974191a7a197a19471949172926591a474ba65b9b4a9a9b5a7b597b5) = box11985_8_gram26_run0 :=
  box11985_8_gram26_run0_eq

def box11985_8_gram26 : Tree 12 := .close 14 0x974191a7a197a19471949172926591a474ba65b9b4a9a9b5a7b597b5
private theorem box11985_8_gram26_checked : box11985_8_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram26_run (by decide +kernel)

def box11985_8_gram24 : Tree 12 := .split 6 0x92b6b285829592b6b285a975 5 11 (-80006588117722) box11985_8_gram25 box11985_8_gram26
private theorem box11985_8_gram24_checked : box11985_8_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram24_run box11985_8_gram24_left_eq box11985_8_gram24_right_eq box11985_8_gram25_checked box11985_8_gram26_checked

def box11985_8_gram20 : Tree 12 := .split 2 0x87baa7b5 5 9 (-83813491570598) box11985_8_gram21 box11985_8_gram24
private theorem box11985_8_gram20_checked : box11985_8_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram20_run box11985_8_gram20_left_eq box11985_8_gram20_right_eq box11985_8_gram21_checked box11985_8_gram24_checked

def box11985_8_gram14 : Tree 12 := .split 0 0x0 5 11 (-91561698861648) box11985_8_gram15 box11985_8_gram20
private theorem box11985_8_gram14_checked : box11985_8_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram14_run box11985_8_gram14_left_eq box11985_8_gram14_right_eq box11985_8_gram15_checked box11985_8_gram20_checked

private theorem box11985_8_gram27_run : box11985_8_gram13_right.bind (run row11985Orientation.signs 0 0x0) = box11985_8_gram13_right :=
  run_from_zero row11985Orientation.signs 0 box11985_8_gram13_right

private def box11985_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram13_right 0 0 5 11 (-91561698861648) false).map Grid.toRows)
private def box11985_8_gram27_left : Option (Grid 12) := box11985_8_gram27_leftRows.map Grid.ofRows
private theorem box11985_8_gram27_left_eq : splitChild? row11985Orientation.signs box11985_8_gram13_right 0 0 5 11 (-91561698861648) false = box11985_8_gram27_left := by decide +kernel

private def box11985_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram13_right 0 0 5 11 (-91561698861648) true).map Grid.toRows)
private def box11985_8_gram27_right : Option (Grid 12) := box11985_8_gram27_rightRows.map Grid.ofRows
private theorem box11985_8_gram27_right_eq : splitChild? row11985Orientation.signs box11985_8_gram13_right 0 0 5 11 (-91561698861648) true = box11985_8_gram27_right := by decide +kernel

private def box11985_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram27_left.bind (run row11985Orientation.signs 3 0x54baa7b5b495))).map Grid.toRows)
private def box11985_8_gram28_run0 : Option (Grid 12) := box11985_8_gram28_run0Rows.map Grid.ofRows
private theorem box11985_8_gram28_run0_eq : (box11985_8_gram27_left.bind (run row11985Orientation.signs 3 0x54baa7b5b495)) = box11985_8_gram28_run0 := by decide +kernel

private theorem box11985_8_gram28_run : box11985_8_gram27_left.bind (run row11985Orientation.signs 3 0x54baa7b5b495) = box11985_8_gram28_run0 :=
  box11985_8_gram28_run0_eq

private def box11985_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram28_run0 0 0 5 9 (-42758520122261) false).map Grid.toRows)
private def box11985_8_gram28_left : Option (Grid 12) := box11985_8_gram28_leftRows.map Grid.ofRows
private theorem box11985_8_gram28_left_eq : splitChild? row11985Orientation.signs box11985_8_gram28_run0 0 0 5 9 (-42758520122261) false = box11985_8_gram28_left := by decide +kernel

private def box11985_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram28_run0 0 0 5 9 (-42758520122261) true).map Grid.toRows)
private def box11985_8_gram28_right : Option (Grid 12) := box11985_8_gram28_rightRows.map Grid.ofRows
private theorem box11985_8_gram28_right_eq : splitChild? row11985Orientation.signs box11985_8_gram28_run0 0 0 5 9 (-42758520122261) true = box11985_8_gram28_right := by decide +kernel

private def box11985_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram28_left.bind (run row11985Orientation.signs 6 0x92b6b295a97554ba92b6b495))).map Grid.toRows)
private def box11985_8_gram29_run0 : Option (Grid 12) := box11985_8_gram29_run0Rows.map Grid.ofRows
private theorem box11985_8_gram29_run0_eq : (box11985_8_gram28_left.bind (run row11985Orientation.signs 6 0x92b6b295a97554ba92b6b495)) = box11985_8_gram29_run0 := by decide +kernel

private theorem box11985_8_gram29_run : box11985_8_gram28_left.bind (run row11985Orientation.signs 6 0x92b6b295a97554ba92b6b495) = box11985_8_gram29_run0 :=
  box11985_8_gram29_run0_eq

private def box11985_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram29_run0 0 0 5 11 (-103116809605574) false).map Grid.toRows)
private def box11985_8_gram29_left : Option (Grid 12) := box11985_8_gram29_leftRows.map Grid.ofRows
private theorem box11985_8_gram29_left_eq : splitChild? row11985Orientation.signs box11985_8_gram29_run0 0 0 5 11 (-103116809605574) false = box11985_8_gram29_left := by decide +kernel

private def box11985_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram29_run0 0 0 5 11 (-103116809605574) true).map Grid.toRows)
private def box11985_8_gram29_right : Option (Grid 12) := box11985_8_gram29_rightRows.map Grid.ofRows
private theorem box11985_8_gram29_right_eq : splitChild? row11985Orientation.signs box11985_8_gram29_run0 0 0 5 11 (-103116809605574) true = box11985_8_gram29_right := by decide +kernel

private def box11985_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram29_left.bind (run row11985Orientation.signs 12 0xa19791a4a194a172917292b6b296a9b5a7b597b5a2b592b5))).map Grid.toRows)
private def box11985_8_gram30_run0 : Option (Grid 12) := box11985_8_gram30_run0Rows.map Grid.ofRows
private theorem box11985_8_gram30_run0_eq : (box11985_8_gram29_left.bind (run row11985Orientation.signs 12 0xa19791a4a194a172917292b6b296a9b5a7b597b5a2b592b5)) = box11985_8_gram30_run0 := by decide +kernel

private theorem box11985_8_gram30_run : box11985_8_gram29_left.bind (run row11985Orientation.signs 12 0xa19791a4a194a172917292b6b296a9b5a7b597b5a2b592b5) = box11985_8_gram30_run0 :=
  box11985_8_gram30_run0_eq

def box11985_8_gram30 : Tree 12 := .close 12 0xa19791a4a194a172917292b6b296a9b5a7b597b5a2b592b5
private theorem box11985_8_gram30_checked : box11985_8_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram30_run (by decide +kernel)

private def box11985_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram29_right.bind (run row11985Orientation.signs 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295))).map Grid.toRows)
private def box11985_8_gram31_run0 : Option (Grid 12) := box11985_8_gram31_run0Rows.map Grid.ofRows
private theorem box11985_8_gram31_run0_eq : (box11985_8_gram29_right.bind (run row11985Orientation.signs 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295)) = box11985_8_gram31_run0 := by decide +kernel

private theorem box11985_8_gram31_run : box11985_8_gram29_right.bind (run row11985Orientation.signs 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295) = box11985_8_gram31_run0 :=
  box11985_8_gram31_run0_eq

def box11985_8_gram31 : Tree 12 := .close 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295
private theorem box11985_8_gram31_checked : box11985_8_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram31_run (by decide +kernel)

def box11985_8_gram29 : Tree 12 := .split 6 0x92b6b295a97554ba92b6b495 5 11 (-103116809605574) box11985_8_gram30 box11985_8_gram31
private theorem box11985_8_gram29_checked : box11985_8_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram29_run box11985_8_gram29_left_eq box11985_8_gram29_right_eq box11985_8_gram30_checked box11985_8_gram31_checked

private def box11985_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram28_right.bind (run row11985Orientation.signs 6 0x926591a465b9a9b57495a975))).map Grid.toRows)
private def box11985_8_gram32_run0 : Option (Grid 12) := box11985_8_gram32_run0Rows.map Grid.ofRows
private theorem box11985_8_gram32_run0_eq : (box11985_8_gram28_right.bind (run row11985Orientation.signs 6 0x926591a465b9a9b57495a975)) = box11985_8_gram32_run0 := by decide +kernel

private theorem box11985_8_gram32_run : box11985_8_gram28_right.bind (run row11985Orientation.signs 6 0x926591a465b9a9b57495a975) = box11985_8_gram32_run0 :=
  box11985_8_gram32_run0_eq

private def box11985_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram32_run0 0 0 5 11 (-103116809605574) false).map Grid.toRows)
private def box11985_8_gram32_left : Option (Grid 12) := box11985_8_gram32_leftRows.map Grid.ofRows
private theorem box11985_8_gram32_left_eq : splitChild? row11985Orientation.signs box11985_8_gram32_run0 0 0 5 11 (-103116809605574) false = box11985_8_gram32_left := by decide +kernel

private def box11985_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram32_run0 0 0 5 11 (-103116809605574) true).map Grid.toRows)
private def box11985_8_gram32_right : Option (Grid 12) := box11985_8_gram32_rightRows.map Grid.ofRows
private theorem box11985_8_gram32_right_eq : splitChild? row11985Orientation.signs box11985_8_gram32_run0 0 0 5 11 (-103116809605574) true = box11985_8_gram32_right := by decide +kernel

private def box11985_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram32_left.bind (run row11985Orientation.signs 10 0xa197a975a1949174917274baa9b5a7b597b5b495))).map Grid.toRows)
private def box11985_8_gram33_run0 : Option (Grid 12) := box11985_8_gram33_run0Rows.map Grid.ofRows
private theorem box11985_8_gram33_run0_eq : (box11985_8_gram32_left.bind (run row11985Orientation.signs 10 0xa197a975a1949174917274baa9b5a7b597b5b495)) = box11985_8_gram33_run0 := by decide +kernel

private theorem box11985_8_gram33_run : box11985_8_gram32_left.bind (run row11985Orientation.signs 10 0xa197a975a1949174917274baa9b5a7b597b5b495) = box11985_8_gram33_run0 :=
  box11985_8_gram33_run0_eq

def box11985_8_gram33 : Tree 12 := .close 10 0xa197a975a1949174917274baa9b5a7b597b5b495
private theorem box11985_8_gram33_checked : box11985_8_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram33_run (by decide +kernel)

private def box11985_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram32_right.bind (run row11985Orientation.signs 9 0x219772959265917474ba65b9a7b597b5b495))).map Grid.toRows)
private def box11985_8_gram34_run0 : Option (Grid 12) := box11985_8_gram34_run0Rows.map Grid.ofRows
private theorem box11985_8_gram34_run0_eq : (box11985_8_gram32_right.bind (run row11985Orientation.signs 9 0x219772959265917474ba65b9a7b597b5b495)) = box11985_8_gram34_run0 := by decide +kernel

private theorem box11985_8_gram34_run : box11985_8_gram32_right.bind (run row11985Orientation.signs 9 0x219772959265917474ba65b9a7b597b5b495) = box11985_8_gram34_run0 :=
  box11985_8_gram34_run0_eq

def box11985_8_gram34 : Tree 12 := .close 9 0x219772959265917474ba65b9a7b597b5b495
private theorem box11985_8_gram34_checked : box11985_8_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram34_run (by decide +kernel)

def box11985_8_gram32 : Tree 12 := .split 6 0x926591a465b9a9b57495a975 5 11 (-103116809605574) box11985_8_gram33 box11985_8_gram34
private theorem box11985_8_gram32_checked : box11985_8_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram32_run box11985_8_gram32_left_eq box11985_8_gram32_right_eq box11985_8_gram33_checked box11985_8_gram34_checked

def box11985_8_gram28 : Tree 12 := .split 3 0x54baa7b5b495 5 9 (-42758520122261) box11985_8_gram29 box11985_8_gram32
private theorem box11985_8_gram28_checked : box11985_8_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram28_run box11985_8_gram28_left_eq box11985_8_gram28_right_eq box11985_8_gram29_checked box11985_8_gram32_checked

private def box11985_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram27_right.bind (run row11985Orientation.signs 2 0x74baa7b5))).map Grid.toRows)
private def box11985_8_gram35_run0 : Option (Grid 12) := box11985_8_gram35_run0Rows.map Grid.ofRows
private theorem box11985_8_gram35_run0_eq : (box11985_8_gram27_right.bind (run row11985Orientation.signs 2 0x74baa7b5)) = box11985_8_gram35_run0 := by decide +kernel

private theorem box11985_8_gram35_run : box11985_8_gram27_right.bind (run row11985Orientation.signs 2 0x74baa7b5) = box11985_8_gram35_run0 :=
  box11985_8_gram35_run0_eq

private def box11985_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram35_run0 0 0 5 9 (-42758520122261) false).map Grid.toRows)
private def box11985_8_gram35_left : Option (Grid 12) := box11985_8_gram35_leftRows.map Grid.ofRows
private theorem box11985_8_gram35_left_eq : splitChild? row11985Orientation.signs box11985_8_gram35_run0 0 0 5 9 (-42758520122261) false = box11985_8_gram35_left := by decide +kernel

private def box11985_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram35_run0 0 0 5 9 (-42758520122261) true).map Grid.toRows)
private def box11985_8_gram35_right : Option (Grid 12) := box11985_8_gram35_rightRows.map Grid.ofRows
private theorem box11985_8_gram35_right_eq : splitChild? row11985Orientation.signs box11985_8_gram35_run0 0 0 5 9 (-42758520122261) true = box11985_8_gram35_right := by decide +kernel

private def box11985_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram35_left.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_8_gram36_run0 : Option (Grid 12) := box11985_8_gram36_run0Rows.map Grid.ofRows
private theorem box11985_8_gram36_run0_eq : (box11985_8_gram35_left.bind (run row11985Orientation.signs 1 0xa975)) = box11985_8_gram36_run0 := by decide +kernel

private theorem box11985_8_gram36_run : box11985_8_gram35_left.bind (run row11985Orientation.signs 1 0xa975) = box11985_8_gram36_run0 :=
  box11985_8_gram36_run0_eq

private def box11985_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram36_run0 0 0 5 11 (-80006588117722) false).map Grid.toRows)
private def box11985_8_gram36_left : Option (Grid 12) := box11985_8_gram36_leftRows.map Grid.ofRows
private theorem box11985_8_gram36_left_eq : splitChild? row11985Orientation.signs box11985_8_gram36_run0 0 0 5 11 (-80006588117722) false = box11985_8_gram36_left := by decide +kernel

private def box11985_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram36_run0 0 0 5 11 (-80006588117722) true).map Grid.toRows)
private def box11985_8_gram36_right : Option (Grid 12) := box11985_8_gram36_rightRows.map Grid.ofRows
private theorem box11985_8_gram36_right_eq : splitChild? row11985Orientation.signs box11985_8_gram36_run0 0 0 5 11 (-80006588117722) true = box11985_8_gram36_right := by decide +kernel

private def box11985_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram36_left.bind (run row11985Orientation.signs 14 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_8_gram37_run0 : Option (Grid 12) := box11985_8_gram37_run0Rows.map Grid.ofRows
private theorem box11985_8_gram37_run0_eq : (box11985_8_gram36_left.bind (run row11985Orientation.signs 14 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495)) = box11985_8_gram37_run0 := by decide +kernel

private theorem box11985_8_gram37_run : box11985_8_gram36_left.bind (run row11985Orientation.signs 14 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495) = box11985_8_gram37_run0 :=
  box11985_8_gram37_run0_eq

def box11985_8_gram37 : Tree 12 := .close 14 0x91749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495
private theorem box11985_8_gram37_checked : box11985_8_gram37.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram37_run (by decide +kernel)

private def box11985_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram36_right.bind (run row11985Orientation.signs 14 0x9174917221303210219774a67695926591a4a6b965b9a9b5a7b597b5))).map Grid.toRows)
private def box11985_8_gram38_run0 : Option (Grid 12) := box11985_8_gram38_run0Rows.map Grid.ofRows
private theorem box11985_8_gram38_run0_eq : (box11985_8_gram36_right.bind (run row11985Orientation.signs 14 0x9174917221303210219774a67695926591a4a6b965b9a9b5a7b597b5)) = box11985_8_gram38_run0 := by decide +kernel

private theorem box11985_8_gram38_run : box11985_8_gram36_right.bind (run row11985Orientation.signs 14 0x9174917221303210219774a67695926591a4a6b965b9a9b5a7b597b5) = box11985_8_gram38_run0 :=
  box11985_8_gram38_run0_eq

def box11985_8_gram38 : Tree 12 := .close 14 0x9174917221303210219774a67695926591a4a6b965b9a9b5a7b597b5
private theorem box11985_8_gram38_checked : box11985_8_gram38.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram38_run (by decide +kernel)

def box11985_8_gram36 : Tree 12 := .split 1 0xa975 5 11 (-80006588117722) box11985_8_gram37 box11985_8_gram38
private theorem box11985_8_gram36_checked : box11985_8_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram36_run box11985_8_gram36_left_eq box11985_8_gram36_right_eq box11985_8_gram37_checked box11985_8_gram38_checked

private def box11985_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram35_right.bind (run row11985Orientation.signs 32 0x51bab1a851a881a751a7b1975197a875b1a4a19471949172517287a174a121303210a194917221303210219774a676957295926591a4873265b9a9b587958295a975))).map Grid.toRows)
private def box11985_8_gram39_run0 : Option (Grid 12) := box11985_8_gram39_run0Rows.map Grid.ofRows
private theorem box11985_8_gram39_run0_eq : (box11985_8_gram35_right.bind (run row11985Orientation.signs 32 0x51bab1a851a881a751a7b1975197a875b1a4a19471949172517287a174a121303210a194917221303210219774a676957295926591a4873265b9a9b587958295a975)) = box11985_8_gram39_run0 := by decide +kernel

private def box11985_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram39_run0.bind (run row11985Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box11985_8_gram39_run32 : Option (Grid 12) := box11985_8_gram39_run32Rows.map Grid.ofRows
private theorem box11985_8_gram39_run32_eq : (box11985_8_gram39_run0.bind (run row11985Orientation.signs 1 0x51ba)) = box11985_8_gram39_run32 := by decide +kernel

private theorem box11985_8_gram39_run : box11985_8_gram35_right.bind (run row11985Orientation.signs 33 0x51bab1a851a881a751a7b1975197a875b1a4a19471949172517287a174a121303210a194917221303210219774a676957295926591a4873265b9a9b587958295a975) = box11985_8_gram39_run32 :=
  run_from_eq row11985Orientation.signs 32 1 0x51bab1a851a881a751a7b1975197a875b1a4a19471949172517287a174a121303210a194917221303210219774a676957295926591a4873265b9a9b587958295a975 box11985_8_gram39_run0_eq (box11985_8_gram39_run32_eq)

def box11985_8_gram39 : Tree 12 := .close 33 0x51bab1a851a881a751a7b1975197a875b1a4a19471949172517287a174a121303210a194917221303210219774a676957295926591a4873265b9a9b587958295a975
private theorem box11985_8_gram39_checked : box11985_8_gram39.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram39_run (by decide +kernel)

def box11985_8_gram35 : Tree 12 := .split 2 0x74baa7b5 5 9 (-42758520122261) box11985_8_gram36 box11985_8_gram39
private theorem box11985_8_gram35_checked : box11985_8_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram35_run box11985_8_gram35_left_eq box11985_8_gram35_right_eq box11985_8_gram36_checked box11985_8_gram39_checked

def box11985_8_gram27 : Tree 12 := .split 0 0x0 5 11 (-91561698861648) box11985_8_gram28 box11985_8_gram35
private theorem box11985_8_gram27_checked : box11985_8_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram27_run box11985_8_gram27_left_eq box11985_8_gram27_right_eq box11985_8_gram28_checked box11985_8_gram35_checked

def box11985_8_gram13 : Tree 12 := .split 0 0x0 5 9 (-63286005846429) box11985_8_gram14 box11985_8_gram27
private theorem box11985_8_gram13_checked : box11985_8_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11985_8_gram13_run box11985_8_gram13_left_eq box11985_8_gram13_right_eq box11985_8_gram14_checked box11985_8_gram27_checked

private def box11985_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram12_right.bind (run row11985Orientation.signs 8 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_8_gram40_run0 : Option (Grid 12) := box11985_8_gram40_run0Rows.map Grid.ofRows
private theorem box11985_8_gram40_run0_eq : (box11985_8_gram12_right.bind (run row11985Orientation.signs 8 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_8_gram40_run0 := by decide +kernel

private theorem box11985_8_gram40_run : box11985_8_gram12_right.bind (run row11985Orientation.signs 8 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_8_gram40_run0 :=
  box11985_8_gram40_run0_eq

private def box11985_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram40_run0 0 0 5 9 (-63286005846429) false).map Grid.toRows)
private def box11985_8_gram40_left : Option (Grid 12) := box11985_8_gram40_leftRows.map Grid.ofRows
private theorem box11985_8_gram40_left_eq : splitChild? row11985Orientation.signs box11985_8_gram40_run0 0 0 5 9 (-63286005846429) false = box11985_8_gram40_left := by decide +kernel

private def box11985_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_8_gram40_run0 0 0 5 9 (-63286005846429) true).map Grid.toRows)
private def box11985_8_gram40_right : Option (Grid 12) := box11985_8_gram40_rightRows.map Grid.ofRows
private theorem box11985_8_gram40_right_eq : splitChild? row11985Orientation.signs box11985_8_gram40_run0 0 0 5 9 (-63286005846429) true = box11985_8_gram40_right := by decide +kernel

private def box11985_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram40_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495))).map Grid.toRows)
private def box11985_8_gram41_run0 : Option (Grid 12) := box11985_8_gram41_run0Rows.map Grid.ofRows
private theorem box11985_8_gram41_run0_eq : (box11985_8_gram40_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495)) = box11985_8_gram41_run0 := by decide +kernel

private theorem box11985_8_gram41_run : box11985_8_gram40_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495) = box11985_8_gram41_run0 :=
  box11985_8_gram41_run0_eq

def box11985_8_gram41 : Tree 12 := .close 8 0x3120219792b6b276917474ba97b5b495
private theorem box11985_8_gram41_checked : box11985_8_gram41.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box11985_8_gram41_run (by decide +kernel)

private def box11985_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_8_gram40_right.bind (run row11985Orientation.signs 22 0x3120219792b6b27697b576b5917474ba65b9b4a9b5a7a9b5a7b597b5b49591a454bab4a9b5a7a9b5a7b5a975))).map Grid.toRows)
private def box11985_8_gram42_run0 : Option (Grid 12) := box11985_8_gram42_run0Rows.map Grid.ofRows
private theorem box11985_8_gram42_run0_eq : (box11985_8_gram40_right.bind (run row11985Orientation.signs 22 0x3120219792b6b27697b576b5917474ba65b9b4a9b5a7a9b5a7b597b5b49591a454bab4a9b5a7a9b5a7b5a975)) = box11985_8_gram42_run0 := by decide +kernel

private theorem box11985_8_gram42_run : box11985_8_gram40_right.bind (run row11985Orientation.signs 22 0x3120219792b6b27697b576b5917474ba65b9b4a9b5a7a9b5a7b597b5b49591a454bab4a9b5a7a9b5a7b5a975) = box11985_8_gram42_run0 :=
  box11985_8_gram42_run0_eq

def box11985_8_gram42 : Tree 12 := .close 22 0x3120219792b6b27697b576b5917474ba65b9b4a9b5a7a9b5a7b597b5b49591a454bab4a9b5a7a9b5a7b5a975
private theorem box11985_8_gram42_checked : box11985_8_gram42.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box11985_8_gram42_run (by decide +kernel)

def box11985_8_gram40 : Tree 12 := .split 8 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5 5 9 (-63286005846429) box11985_8_gram41 box11985_8_gram42
private theorem box11985_8_gram40_checked : box11985_8_gram40.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram40_run box11985_8_gram40_left_eq box11985_8_gram40_right_eq box11985_8_gram41_checked box11985_8_gram42_checked

def box11985_8_gram12 : Tree 12 := .split 0 0x0 5 11 (-68451477373796) box11985_8_gram13 box11985_8_gram40
private theorem box11985_8_gram12_checked : box11985_8_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram12_run box11985_8_gram12_left_eq box11985_8_gram12_right_eq box11985_8_gram13_checked box11985_8_gram40_checked

def box11985_8_gram8 : Tree 12 := .split 0 0x0 5 9 (-104340977294766) box11985_8_gram9 box11985_8_gram12
private theorem box11985_8_gram8_checked : box11985_8_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_8_gram8_run box11985_8_gram8_left_eq box11985_8_gram8_right_eq box11985_8_gram9_checked box11985_8_gram12_checked

def box11985_8_gram0 : Tree 12 := .split 6 0x21303270a3b842a6b3726372 5 11 (-114671920349500) box11985_8_gram1 box11985_8_gram8
private theorem box11985_8_gram0_checked : box11985_8_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_8_start = true :=
  Tree.checkToFrom_split_eq box11985_8_gram0_run box11985_8_gram0_left_eq box11985_8_gram0_right_eq box11985_8_gram1_checked box11985_8_gram8_checked

def box11985_8 : CoherenceTree 12 := .box box11985_8_gram0

theorem box11985_8_checked : box11985_8.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11985_8_gram0)
    box11985_8_start_eq box11985_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
