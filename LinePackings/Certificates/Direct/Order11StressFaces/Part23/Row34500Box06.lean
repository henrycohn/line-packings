module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
private def box34500_6_start : Option (Grid 11) := box34500_6_startRows.map Grid.ofRows
private theorem box34500_6_start_eq : (some (angleStart row34500Pattern row34500Cuts (196796924326324, 197226789392319))) = box34500_6_start := by decide +kernel

private def box34500_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_start.bind (run row34500Orientation.signs 6 0xa16554935093915390436041))).map Grid.toRows)
private def box34500_6_gram0_run0 : Option (Grid 11) := box34500_6_gram0_run0Rows.map Grid.ofRows
private theorem box34500_6_gram0_run0_eq : (box34500_6_start.bind (run row34500Orientation.signs 6 0xa16554935093915390436041)) = box34500_6_gram0_run0 := by decide +kernel

private theorem box34500_6_gram0_run : box34500_6_start.bind (run row34500Orientation.signs 6 0xa16554935093915390436041) = box34500_6_gram0_run0 :=
  box34500_6_gram0_run0_eq

private def box34500_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram0_run0 0 0 0 7 (95469058943211) false).map Grid.toRows)
private def box34500_6_gram0_left : Option (Grid 11) := box34500_6_gram0_leftRows.map Grid.ofRows
private theorem box34500_6_gram0_left_eq : splitChild? row34500Orientation.signs box34500_6_gram0_run0 0 0 0 7 (95469058943211) false = box34500_6_gram0_left := by decide +kernel

private def box34500_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram0_run0 0 0 0 7 (95469058943211) true).map Grid.toRows)
private def box34500_6_gram0_right : Option (Grid 11) := box34500_6_gram0_rightRows.map Grid.ofRows
private theorem box34500_6_gram0_right_eq : splitChild? row34500Orientation.signs box34500_6_gram0_run0 0 0 0 7 (95469058943211) true = box34500_6_gram0_right := by decide +kernel

private def box34500_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_6_gram1_run0 : Option (Grid 11) := box34500_6_gram1_run0Rows.map Grid.ofRows
private theorem box34500_6_gram1_run0_eq : (box34500_6_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_6_gram1_run0 := by decide +kernel

private theorem box34500_6_gram1_run : box34500_6_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_6_gram1_run0 :=
  box34500_6_gram1_run0_eq

private def box34500_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram1_run0 0 0 4 7 (-95469058943212) false).map Grid.toRows)
private def box34500_6_gram1_left : Option (Grid 11) := box34500_6_gram1_leftRows.map Grid.ofRows
private theorem box34500_6_gram1_left_eq : splitChild? row34500Orientation.signs box34500_6_gram1_run0 0 0 4 7 (-95469058943212) false = box34500_6_gram1_left := by decide +kernel

private def box34500_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram1_run0 0 0 4 7 (-95469058943212) true).map Grid.toRows)
private def box34500_6_gram1_right : Option (Grid 11) := box34500_6_gram1_rightRows.map Grid.ofRows
private theorem box34500_6_gram1_right_eq : splitChild? row34500Orientation.signs box34500_6_gram1_run0 0 0 4 7 (-95469058943212) true = box34500_6_gram1_right := by decide +kernel

private def box34500_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094))).map Grid.toRows)
private def box34500_6_gram2_run0 : Option (Grid 11) := box34500_6_gram2_run0Rows.map Grid.ofRows
private theorem box34500_6_gram2_run0_eq : (box34500_6_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094)) = box34500_6_gram2_run0 := by decide +kernel

private theorem box34500_6_gram2_run : box34500_6_gram1_left.bind (run row34500Orientation.signs 3 0x409790877094) = box34500_6_gram2_run0 :=
  box34500_6_gram2_run0_eq

def box34500_6_gram2 : Tree 11 := .close 3 0x409790877094
private theorem box34500_6_gram2_checked : box34500_6_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram2_run (by decide +kernel)

private theorem box34500_6_gram3_run : box34500_6_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_6_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_6_gram1_right

private def box34500_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram1_right 0 0 4 7 (-44590193718658) false).map Grid.toRows)
private def box34500_6_gram3_left : Option (Grid 11) := box34500_6_gram3_leftRows.map Grid.ofRows
private theorem box34500_6_gram3_left_eq : splitChild? row34500Orientation.signs box34500_6_gram1_right 0 0 4 7 (-44590193718658) false = box34500_6_gram3_left := by decide +kernel

private def box34500_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram1_right 0 0 4 7 (-44590193718658) true).map Grid.toRows)
private def box34500_6_gram3_right : Option (Grid 11) := box34500_6_gram3_rightRows.map Grid.ofRows
private theorem box34500_6_gram3_right_eq : splitChild? row34500Orientation.signs box34500_6_gram1_right 0 0 4 7 (-44590193718658) true = box34500_6_gram3_right := by decide +kernel

private def box34500_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram3_left.bind (run row34500Orientation.signs 5 0x71407130719470947340))).map Grid.toRows)
private def box34500_6_gram4_run0 : Option (Grid 11) := box34500_6_gram4_run0Rows.map Grid.ofRows
private theorem box34500_6_gram4_run0_eq : (box34500_6_gram3_left.bind (run row34500Orientation.signs 5 0x71407130719470947340)) = box34500_6_gram4_run0 := by decide +kernel

private theorem box34500_6_gram4_run : box34500_6_gram3_left.bind (run row34500Orientation.signs 5 0x71407130719470947340) = box34500_6_gram4_run0 :=
  box34500_6_gram4_run0_eq

def box34500_6_gram4 : Tree 11 := .close 5 0x71407130719470947340
private theorem box34500_6_gram4_checked : box34500_6_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram4_run (by decide +kernel)

private def box34500_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram3_right.bind (run row34500Orientation.signs 8 0x92744231321021307120321021307194427032707340))).map Grid.toRows)
private def box34500_6_gram5_run0 : Option (Grid 11) := box34500_6_gram5_run0Rows.map Grid.ofRows
private theorem box34500_6_gram5_run0_eq : (box34500_6_gram3_right.bind (run row34500Orientation.signs 8 0x92744231321021307120321021307194427032707340)) = box34500_6_gram5_run0 := by decide +kernel

private def box34500_6_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram5_run0.bind (run row34500Orientation.signs 3 0x927442313210))).map Grid.toRows)
private def box34500_6_gram5_run8 : Option (Grid 11) := box34500_6_gram5_run8Rows.map Grid.ofRows
private theorem box34500_6_gram5_run8_eq : (box34500_6_gram5_run0.bind (run row34500Orientation.signs 3 0x927442313210)) = box34500_6_gram5_run8 := by decide +kernel

private theorem box34500_6_gram5_run : box34500_6_gram3_right.bind (run row34500Orientation.signs 11 0x92744231321021307120321021307194427032707340) = box34500_6_gram5_run8 :=
  run_from_eq row34500Orientation.signs 8 3 0x92744231321021307120321021307194427032707340 box34500_6_gram5_run0_eq (box34500_6_gram5_run8_eq)

private def box34500_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram5_run8 0 0 0 7 (44590193718657) false).map Grid.toRows)
private def box34500_6_gram5_left : Option (Grid 11) := box34500_6_gram5_leftRows.map Grid.ofRows
private theorem box34500_6_gram5_left_eq : splitChild? row34500Orientation.signs box34500_6_gram5_run8 0 0 0 7 (44590193718657) false = box34500_6_gram5_left := by decide +kernel

private def box34500_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram5_run8 0 0 0 7 (44590193718657) true).map Grid.toRows)
private def box34500_6_gram5_right : Option (Grid 11) := box34500_6_gram5_rightRows.map Grid.ofRows
private theorem box34500_6_gram5_right_eq : splitChild? row34500Orientation.signs box34500_6_gram5_run8 0 0 0 7 (44590193718657) true = box34500_6_gram5_right := by decide +kernel

private def box34500_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram5_left.bind (run row34500Orientation.signs 5 0x75937541754073207120))).map Grid.toRows)
private def box34500_6_gram6_run0 : Option (Grid 11) := box34500_6_gram6_run0Rows.map Grid.ofRows
private theorem box34500_6_gram6_run0_eq : (box34500_6_gram5_left.bind (run row34500Orientation.signs 5 0x75937541754073207120)) = box34500_6_gram6_run0 := by decide +kernel

private theorem box34500_6_gram6_run : box34500_6_gram5_left.bind (run row34500Orientation.signs 5 0x75937541754073207120) = box34500_6_gram6_run0 :=
  box34500_6_gram6_run0_eq

def box34500_6_gram6 : Tree 11 := .close 5 0x75937541754073207120
private theorem box34500_6_gram6_checked : box34500_6_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram6_run (by decide +kernel)

private def box34500_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram5_right.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093907275419041762160217490987092707540934091405430923091302130509380439072847180418470327073407140))).map Grid.toRows)
private def box34500_6_gram7_run0 : Option (Grid 11) := box34500_6_gram7_run0Rows.map Grid.ofRows
private theorem box34500_6_gram7_run0_eq : (box34500_6_gram5_right.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093907275419041762160217490987092707540934091405430923091302130509380439072847180418470327073407140)) = box34500_6_gram7_run0 := by decide +kernel

private def box34500_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram7_run0.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a98560747064859380939072754190417621602174909870927075409340914054309230913021305093))).map Grid.toRows)
private def box34500_6_gram7_run8 : Option (Grid 11) := box34500_6_gram7_run8Rows.map Grid.ofRows
private theorem box34500_6_gram7_run8_eq : (box34500_6_gram7_run0.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a98560747064859380939072754190417621602174909870927075409340914054309230913021305093)) = box34500_6_gram7_run8 := by decide +kernel

private def box34500_6_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram7_run8.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a985607470648593809390727541904176216021749098709270))).map Grid.toRows)
private def box34500_6_gram7_run16 : Option (Grid 11) := box34500_6_gram7_run16Rows.map Grid.ofRows
private theorem box34500_6_gram7_run16_eq : (box34500_6_gram7_run8.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a985607470648593809390727541904176216021749098709270)) = box34500_6_gram7_run16 := by decide +kernel

private def box34500_6_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram7_run16.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093))).map Grid.toRows)
private def box34500_6_gram7_run24 : Option (Grid 11) := box34500_6_gram7_run24Rows.map Grid.ofRows
private theorem box34500_6_gram7_run24_eq : (box34500_6_gram7_run16.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093)) = box34500_6_gram7_run24 := by decide +kernel

private def box34500_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram7_run24.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a0985297))).map Grid.toRows)
private def box34500_6_gram7_run32 : Option (Grid 11) := box34500_6_gram7_run32Rows.map Grid.ofRows
private theorem box34500_6_gram7_run32_eq : (box34500_6_gram7_run24.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140823052103210a0985297)) = box34500_6_gram7_run32 := by decide +kernel

private def box34500_6_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram7_run32.bind (run row34500Orientation.signs 2 0xa261a251))).map Grid.toRows)
private def box34500_6_gram7_run40 : Option (Grid 11) := box34500_6_gram7_run40Rows.map Grid.ofRows
private theorem box34500_6_gram7_run40_eq : (box34500_6_gram7_run32.bind (run row34500Orientation.signs 2 0xa261a251)) = box34500_6_gram7_run40 := by decide +kernel

private theorem box34500_6_gram7_run : box34500_6_gram5_right.bind (run row34500Orientation.signs 42 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093907275419041762160217490987092707540934091405430923091302130509380439072847180418470327073407140) = box34500_6_gram7_run40 :=
  run_from_eq row34500Orientation.signs 8 34 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093907275419041762160217490987092707540934091405430923091302130509380439072847180418470327073407140 box34500_6_gram7_run0_eq (run_from_eq row34500Orientation.signs 8 26 0xa261a2512180a1606140823052103210a09852975097a087a195a98560747064859380939072754190417621602174909870927075409340914054309230913021305093 box34500_6_gram7_run8_eq (run_from_eq row34500Orientation.signs 8 18 0xa261a2512180a1606140823052103210a09852975097a087a195a985607470648593809390727541904176216021749098709270 box34500_6_gram7_run16_eq (run_from_eq row34500Orientation.signs 8 10 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093 box34500_6_gram7_run24_eq (run_from_eq row34500Orientation.signs 8 2 0xa261a2512180a1606140823052103210a0985297 box34500_6_gram7_run32_eq (box34500_6_gram7_run40_eq)))))

def box34500_6_gram7 : Tree 11 := .close 42 0xa261a2512180a1606140823052103210a09852975097a087a195a9856074706485938093907275419041762160217490987092707540934091405430923091302130509380439072847180418470327073407140
private theorem box34500_6_gram7_checked : box34500_6_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box34500_6_gram7_run (by decide +kernel)

def box34500_6_gram5 : Tree 11 := .split 11 0x92744231321021307120321021307194427032707340 0 7 (44590193718657) box34500_6_gram6 box34500_6_gram7
private theorem box34500_6_gram5_checked : box34500_6_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram5_run box34500_6_gram5_left_eq box34500_6_gram5_right_eq box34500_6_gram6_checked box34500_6_gram7_checked

def box34500_6_gram3 : Tree 11 := .split 0 0x0 4 7 (-44590193718658) box34500_6_gram4 box34500_6_gram5
private theorem box34500_6_gram3_checked : box34500_6_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram3_run box34500_6_gram3_left_eq box34500_6_gram3_right_eq box34500_6_gram4_checked box34500_6_gram5_checked

def box34500_6_gram1 : Tree 11 := .split 1 0x9072 4 7 (-95469058943212) box34500_6_gram2 box34500_6_gram3
private theorem box34500_6_gram1_checked : box34500_6_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_6_gram1_run box34500_6_gram1_left_eq box34500_6_gram1_right_eq box34500_6_gram2_checked box34500_6_gram3_checked

private theorem box34500_6_gram8_run : box34500_6_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_6_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_6_gram0_right

private def box34500_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram0_right 0 0 4 7 (-95469058943212) false).map Grid.toRows)
private def box34500_6_gram8_left : Option (Grid 11) := box34500_6_gram8_leftRows.map Grid.ofRows
private theorem box34500_6_gram8_left_eq : splitChild? row34500Orientation.signs box34500_6_gram0_right 0 0 4 7 (-95469058943212) false = box34500_6_gram8_left := by decide +kernel

private def box34500_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram0_right 0 0 4 7 (-95469058943212) true).map Grid.toRows)
private def box34500_6_gram8_right : Option (Grid 11) := box34500_6_gram8_rightRows.map Grid.ofRows
private theorem box34500_6_gram8_right_eq : splitChild? row34500Orientation.signs box34500_6_gram0_right 0 0 4 7 (-95469058943212) true = box34500_6_gram8_right := by decide +kernel

private theorem box34500_6_gram9_run : box34500_6_gram8_left.bind (run row34500Orientation.signs 0 0x0) = box34500_6_gram8_left :=
  run_from_zero row34500Orientation.signs 0 box34500_6_gram8_left

private def box34500_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram8_left 0 0 0 7 (146347924167765) false).map Grid.toRows)
private def box34500_6_gram9_left : Option (Grid 11) := box34500_6_gram9_leftRows.map Grid.ofRows
private theorem box34500_6_gram9_left_eq : splitChild? row34500Orientation.signs box34500_6_gram8_left 0 0 0 7 (146347924167765) false = box34500_6_gram9_left := by decide +kernel

private def box34500_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram8_left 0 0 0 7 (146347924167765) true).map Grid.toRows)
private def box34500_6_gram9_right : Option (Grid 11) := box34500_6_gram9_rightRows.map Grid.ofRows
private theorem box34500_6_gram9_right_eq : splitChild? row34500Orientation.signs box34500_6_gram8_left 0 0 0 7 (146347924167765) true = box34500_6_gram9_right := by decide +kernel

private def box34500_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram9_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_6_gram10_run0 : Option (Grid 11) := box34500_6_gram10_run0Rows.map Grid.ofRows
private theorem box34500_6_gram10_run0_eq : (box34500_6_gram9_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_6_gram10_run0 := by decide +kernel

private theorem box34500_6_gram10_run : box34500_6_gram9_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_6_gram10_run0 :=
  box34500_6_gram10_run0_eq

private def box34500_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram10_run0 0 0 4 7 (-146347924167766) false).map Grid.toRows)
private def box34500_6_gram10_left : Option (Grid 11) := box34500_6_gram10_leftRows.map Grid.ofRows
private theorem box34500_6_gram10_left_eq : splitChild? row34500Orientation.signs box34500_6_gram10_run0 0 0 4 7 (-146347924167766) false = box34500_6_gram10_left := by decide +kernel

private def box34500_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram10_run0 0 0 4 7 (-146347924167766) true).map Grid.toRows)
private def box34500_6_gram10_right : Option (Grid 11) := box34500_6_gram10_rightRows.map Grid.ofRows
private theorem box34500_6_gram10_right_eq : splitChild? row34500Orientation.signs box34500_6_gram10_run0 0 0 4 7 (-146347924167766) true = box34500_6_gram10_right := by decide +kernel

private def box34500_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram10_left.bind (run row34500Orientation.signs 8 0x90739043937073509087987570948571504171305497908771a59875759380737340))).map Grid.toRows)
private def box34500_6_gram11_run0 : Option (Grid 11) := box34500_6_gram11_run0Rows.map Grid.ofRows
private theorem box34500_6_gram11_run0_eq : (box34500_6_gram10_left.bind (run row34500Orientation.signs 8 0x90739043937073509087987570948571504171305497908771a59875759380737340)) = box34500_6_gram11_run0 := by decide +kernel

private def box34500_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram11_run0.bind (run row34500Orientation.signs 8 0x907390439370735090879875709485715041))).map Grid.toRows)
private def box34500_6_gram11_run8 : Option (Grid 11) := box34500_6_gram11_run8Rows.map Grid.ofRows
private theorem box34500_6_gram11_run8_eq : (box34500_6_gram11_run0.bind (run row34500Orientation.signs 8 0x907390439370735090879875709485715041)) = box34500_6_gram11_run8 := by decide +kernel

private def box34500_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram11_run8.bind (run row34500Orientation.signs 1 0x9073))).map Grid.toRows)
private def box34500_6_gram11_run16 : Option (Grid 11) := box34500_6_gram11_run16Rows.map Grid.ofRows
private theorem box34500_6_gram11_run16_eq : (box34500_6_gram11_run8.bind (run row34500Orientation.signs 1 0x9073)) = box34500_6_gram11_run16 := by decide +kernel

private theorem box34500_6_gram11_run : box34500_6_gram10_left.bind (run row34500Orientation.signs 17 0x90739043937073509087987570948571504171305497908771a59875759380737340) = box34500_6_gram11_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x90739043937073509087987570948571504171305497908771a59875759380737340 box34500_6_gram11_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x907390439370735090879875709485715041 box34500_6_gram11_run8_eq (box34500_6_gram11_run16_eq))

def box34500_6_gram11 : Tree 11 := .close 17 0x90739043937073509087987570948571504171305497908771a59875759380737340
private theorem box34500_6_gram11_checked : box34500_6_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram11_run (by decide +kernel)

private def box34500_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram10_right.bind (run row34500Orientation.signs 6 0x704242909270427070949074))).map Grid.toRows)
private def box34500_6_gram12_run0 : Option (Grid 11) := box34500_6_gram12_run0Rows.map Grid.ofRows
private theorem box34500_6_gram12_run0_eq : (box34500_6_gram10_right.bind (run row34500Orientation.signs 6 0x704242909270427070949074)) = box34500_6_gram12_run0 := by decide +kernel

private theorem box34500_6_gram12_run : box34500_6_gram10_right.bind (run row34500Orientation.signs 6 0x704242909270427070949074) = box34500_6_gram12_run0 :=
  box34500_6_gram12_run0_eq

def box34500_6_gram12 : Tree 11 := .close 6 0x704242909270427070949074
private theorem box34500_6_gram12_checked : box34500_6_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box34500_6_gram12_run (by decide +kernel)

def box34500_6_gram10 : Tree 11 := .split 1 0x9072 4 7 (-146347924167766) box34500_6_gram11 box34500_6_gram12
private theorem box34500_6_gram10_checked : box34500_6_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box34500_6_gram10_run box34500_6_gram10_left_eq box34500_6_gram10_right_eq box34500_6_gram11_checked box34500_6_gram12_checked

private def box34500_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram9_right.bind (run row34500Orientation.signs 2 0x73407320))).map Grid.toRows)
private def box34500_6_gram13_run0 : Option (Grid 11) := box34500_6_gram13_run0Rows.map Grid.ofRows
private theorem box34500_6_gram13_run0_eq : (box34500_6_gram9_right.bind (run row34500Orientation.signs 2 0x73407320)) = box34500_6_gram13_run0 := by decide +kernel

private theorem box34500_6_gram13_run : box34500_6_gram9_right.bind (run row34500Orientation.signs 2 0x73407320) = box34500_6_gram13_run0 :=
  box34500_6_gram13_run0_eq

private def box34500_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram13_run0 0 0 4 7 (-146347924167766) false).map Grid.toRows)
private def box34500_6_gram13_left : Option (Grid 11) := box34500_6_gram13_leftRows.map Grid.ofRows
private theorem box34500_6_gram13_left_eq : splitChild? row34500Orientation.signs box34500_6_gram13_run0 0 0 4 7 (-146347924167766) false = box34500_6_gram13_left := by decide +kernel

private def box34500_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram13_run0 0 0 4 7 (-146347924167766) true).map Grid.toRows)
private def box34500_6_gram13_right : Option (Grid 11) := box34500_6_gram13_rightRows.map Grid.ofRows
private theorem box34500_6_gram13_right_eq : splitChild? row34500Orientation.signs box34500_6_gram13_run0 0 0 4 7 (-146347924167766) true = box34500_6_gram13_right := by decide +kernel

private def box34500_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram13_left.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a975769473947184759380738471327073407140))).map Grid.toRows)
private def box34500_6_gram14_run0 : Option (Grid 11) := box34500_6_gram14_run0Rows.map Grid.ofRows
private theorem box34500_6_gram14_run0_eq : (box34500_6_gram13_left.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a975769473947184759380738471327073407140)) = box34500_6_gram14_run0 := by decide +kernel

private def box34500_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run0.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a9757694))).map Grid.toRows)
private def box34500_6_gram14_run8 : Option (Grid 11) := box34500_6_gram14_run8Rows.map Grid.ofRows
private theorem box34500_6_gram14_run8_eq : (box34500_6_gram14_run0.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a9757694)) = box34500_6_gram14_run8 := by decide +kernel

private def box34500_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run8.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287))).map Grid.toRows)
private def box34500_6_gram14_run16 : Option (Grid 11) := box34500_6_gram14_run16Rows.map Grid.ofRows
private theorem box34500_6_gram14_run16_eq : (box34500_6_gram14_run8.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287)) = box34500_6_gram14_run16 := by decide +kernel

private def box34500_6_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run16.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a4639253607280613260964086406340614076209087987552736043))).map Grid.toRows)
private def box34500_6_gram14_run24 : Option (Grid 11) := box34500_6_gram14_run24Rows.map Grid.ofRows
private theorem box34500_6_gram14_run24_eq : (box34500_6_gram14_run16.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a4639253607280613260964086406340614076209087987552736043)) = box34500_6_gram14_run24 := by decide +kernel

private def box34500_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run24.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a46392536072806132609640))).map Grid.toRows)
private def box34500_6_gram14_run32 : Option (Grid 11) := box34500_6_gram14_run32Rows.map Grid.ofRows
private theorem box34500_6_gram14_run32_eq : (box34500_6_gram14_run24.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a46392536072806132609640)) = box34500_6_gram14_run32 := by decide +kernel

private def box34500_6_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run32.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164))).map Grid.toRows)
private def box34500_6_gram14_run40 : Option (Grid 11) := box34500_6_gram14_run40Rows.map Grid.ofRows
private theorem box34500_6_gram14_run40_eq : (box34500_6_gram14_run32.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164)) = box34500_6_gram14_run40 := by decide +kernel

private def box34500_6_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run40.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a4607160))).map Grid.toRows)
private def box34500_6_gram14_run48 : Option (Grid 11) := box34500_6_gram14_run48Rows.map Grid.ofRows
private theorem box34500_6_gram14_run48_eq : (box34500_6_gram14_run40.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a4607160)) = box34500_6_gram14_run48 := by decide +kernel

private def box34500_6_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run48.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a08452939273))).map Grid.toRows)
private def box34500_6_gram14_run56 : Option (Grid 11) := box34500_6_gram14_run56Rows.map Grid.ofRows
private theorem box34500_6_gram14_run56_eq : (box34500_6_gram14_run48.bind (run row34500Orientation.signs 8 0x506265a160a150a16571a061a0517621a16050a6a1957194a08452939273)) = box34500_6_gram14_run56 := by decide +kernel

private def box34500_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram14_run56.bind (run row34500Orientation.signs 7 0x506265a160a150a16571a061a051))).map Grid.toRows)
private def box34500_6_gram14_run64 : Option (Grid 11) := box34500_6_gram14_run64Rows.map Grid.ofRows
private theorem box34500_6_gram14_run64_eq : (box34500_6_gram14_run56.bind (run row34500Orientation.signs 7 0x506265a160a150a16571a061a051)) = box34500_6_gram14_run64 := by decide +kernel

private theorem box34500_6_gram14_run : box34500_6_gram13_left.bind (run row34500Orientation.signs 71 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a975769473947184759380738471327073407140) = box34500_6_gram14_run64 :=
  run_from_eq row34500Orientation.signs 8 63 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a975769473947184759380738471327073407140 box34500_6_gram14_run0_eq (run_from_eq row34500Orientation.signs 8 55 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a9757694 box34500_6_gram14_run8_eq (run_from_eq row34500Orientation.signs 8 47 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287 box34500_6_gram14_run16_eq (run_from_eq row34500Orientation.signs 8 39 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a4639253607280613260964086406340614076209087987552736043 box34500_6_gram14_run24_eq (run_from_eq row34500Orientation.signs 8 31 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a46392536072806132609640 box34500_6_gram14_run32_eq (run_from_eq row34500Orientation.signs 8 23 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164 box34500_6_gram14_run40_eq (run_from_eq row34500Orientation.signs 8 15 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a4607160 box34500_6_gram14_run48_eq (run_from_eq row34500Orientation.signs 8 7 0x506265a160a150a16571a061a0517621a16050a6a1957194a08452939273 box34500_6_gram14_run56_eq (box34500_6_gram14_run64_eq))))))))

def box34500_6_gram14 : Tree 11 := .close 71 0x506265a160a150a16571a061a0517621a16050a6a1957194a0845293927360727162913265718471a061a460716061402130762032102196a16571949164a0839273a463925360728061326096408640634061407620908798755273604360726571a06185417620631054975287607284718270213071a5a395a975769473947184759380738471327073407140
private theorem box34500_6_gram14_checked : box34500_6_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram14_run (by decide +kernel)

private def box34500_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram13_right.bind (run row34500Orientation.signs 1 0x7594))).map Grid.toRows)
private def box34500_6_gram15_run0 : Option (Grid 11) := box34500_6_gram15_run0Rows.map Grid.ofRows
private theorem box34500_6_gram15_run0_eq : (box34500_6_gram13_right.bind (run row34500Orientation.signs 1 0x7594)) = box34500_6_gram15_run0 := by decide +kernel

private theorem box34500_6_gram15_run : box34500_6_gram13_right.bind (run row34500Orientation.signs 1 0x7594) = box34500_6_gram15_run0 :=
  box34500_6_gram15_run0_eq

private def box34500_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram15_run0 0 0 0 7 (171787356780042) false).map Grid.toRows)
private def box34500_6_gram15_left : Option (Grid 11) := box34500_6_gram15_leftRows.map Grid.ofRows
private theorem box34500_6_gram15_left_eq : splitChild? row34500Orientation.signs box34500_6_gram15_run0 0 0 0 7 (171787356780042) false = box34500_6_gram15_left := by decide +kernel

private def box34500_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram15_run0 0 0 0 7 (171787356780042) true).map Grid.toRows)
private def box34500_6_gram15_right : Option (Grid 11) := box34500_6_gram15_rightRows.map Grid.ofRows
private theorem box34500_6_gram15_right_eq : splitChild? row34500Orientation.signs box34500_6_gram15_run0 0 0 0 7 (171787356780042) true = box34500_6_gram15_right := by decide +kernel

private def box34500_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram15_left.bind (run row34500Orientation.signs 8 0x81a6a175a78186717621a165719465712130917696747593764242703270734071407130))).map Grid.toRows)
private def box34500_6_gram16_run0 : Option (Grid 11) := box34500_6_gram16_run0Rows.map Grid.ofRows
private theorem box34500_6_gram16_run0_eq : (box34500_6_gram15_left.bind (run row34500Orientation.signs 8 0x81a6a175a78186717621a165719465712130917696747593764242703270734071407130)) = box34500_6_gram16_run0 := by decide +kernel

private def box34500_6_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram16_run0.bind (run row34500Orientation.signs 8 0x81a6a175a78186717621a1657194657121309176))).map Grid.toRows)
private def box34500_6_gram16_run8 : Option (Grid 11) := box34500_6_gram16_run8Rows.map Grid.ofRows
private theorem box34500_6_gram16_run8_eq : (box34500_6_gram16_run0.bind (run row34500Orientation.signs 8 0x81a6a175a78186717621a1657194657121309176)) = box34500_6_gram16_run8 := by decide +kernel

private def box34500_6_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram16_run8.bind (run row34500Orientation.signs 2 0x81a6a175))).map Grid.toRows)
private def box34500_6_gram16_run16 : Option (Grid 11) := box34500_6_gram16_run16Rows.map Grid.ofRows
private theorem box34500_6_gram16_run16_eq : (box34500_6_gram16_run8.bind (run row34500Orientation.signs 2 0x81a6a175)) = box34500_6_gram16_run16 := by decide +kernel

private theorem box34500_6_gram16_run : box34500_6_gram15_left.bind (run row34500Orientation.signs 18 0x81a6a175a78186717621a165719465712130917696747593764242703270734071407130) = box34500_6_gram16_run16 :=
  run_from_eq row34500Orientation.signs 8 10 0x81a6a175a78186717621a165719465712130917696747593764242703270734071407130 box34500_6_gram16_run0_eq (run_from_eq row34500Orientation.signs 8 2 0x81a6a175a78186717621a1657194657121309176 box34500_6_gram16_run8_eq (box34500_6_gram16_run16_eq))

def box34500_6_gram16 : Tree 11 := .close 18 0x81a6a175a78186717621a165719465712130917696747593764242703270734071407130
private theorem box34500_6_gram16_checked : box34500_6_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram16_run (by decide +kernel)

private def box34500_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram15_right.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818561756165a885a686a5a165867185716571762171947681918771948621918798328271714071302130927475934270327073407320))).map Grid.toRows)
private def box34500_6_gram17_run0 : Option (Grid 11) := box34500_6_gram17_run0Rows.map Grid.ofRows
private theorem box34500_6_gram17_run0_eq : (box34500_6_gram15_right.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818561756165a885a686a5a165867185716571762171947681918771948621918798328271714071302130927475934270327073407320)) = box34500_6_gram17_run0 := by decide +kernel

private def box34500_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram17_run0.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818561756165a885a686a5a1658671857165717621719476819187719486219187983282717140))).map Grid.toRows)
private def box34500_6_gram17_run8 : Option (Grid 11) := box34500_6_gram17_run8Rows.map Grid.ofRows
private theorem box34500_6_gram17_run8_eq : (box34500_6_gram17_run0.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818561756165a885a686a5a1658671857165717621719476819187719486219187983282717140)) = box34500_6_gram17_run8 := by decide +kernel

private def box34500_6_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram17_run8.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818561756165a885a686a5a16586718571657176217194))).map Grid.toRows)
private def box34500_6_gram17_run16 : Option (Grid 11) := box34500_6_gram17_run16Rows.map Grid.ofRows
private theorem box34500_6_gram17_run16_eq : (box34500_6_gram17_run8.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818561756165a885a686a5a16586718571657176217194)) = box34500_6_gram17_run16 := by decide +kernel

private def box34500_6_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram17_run16.bind (run row34500Orientation.signs 7 0xa18686a5a175a7818561756165a8))).map Grid.toRows)
private def box34500_6_gram17_run24 : Option (Grid 11) := box34500_6_gram17_run24Rows.map Grid.ofRows
private theorem box34500_6_gram17_run24_eq : (box34500_6_gram17_run16.bind (run row34500Orientation.signs 7 0xa18686a5a175a7818561756165a8)) = box34500_6_gram17_run24 := by decide +kernel

private theorem box34500_6_gram17_run : box34500_6_gram15_right.bind (run row34500Orientation.signs 31 0xa18686a5a175a7818561756165a885a686a5a165867185716571762171947681918771948621918798328271714071302130927475934270327073407320) = box34500_6_gram17_run24 :=
  run_from_eq row34500Orientation.signs 8 23 0xa18686a5a175a7818561756165a885a686a5a165867185716571762171947681918771948621918798328271714071302130927475934270327073407320 box34500_6_gram17_run0_eq (run_from_eq row34500Orientation.signs 8 15 0xa18686a5a175a7818561756165a885a686a5a1658671857165717621719476819187719486219187983282717140 box34500_6_gram17_run8_eq (run_from_eq row34500Orientation.signs 8 7 0xa18686a5a175a7818561756165a885a686a5a16586718571657176217194 box34500_6_gram17_run16_eq (box34500_6_gram17_run24_eq)))

def box34500_6_gram17 : Tree 11 := .close 31 0xa18686a5a175a7818561756165a885a686a5a165867185716571762171947681918771948621918798328271714071302130927475934270327073407320
private theorem box34500_6_gram17_checked : box34500_6_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box34500_6_gram17_run (by decide +kernel)

def box34500_6_gram15 : Tree 11 := .split 1 0x7594 0 7 (171787356780042) box34500_6_gram16 box34500_6_gram17
private theorem box34500_6_gram15_checked : box34500_6_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram15_run box34500_6_gram15_left_eq box34500_6_gram15_right_eq box34500_6_gram16_checked box34500_6_gram17_checked

def box34500_6_gram13 : Tree 11 := .split 2 0x73407320 4 7 (-146347924167766) box34500_6_gram14 box34500_6_gram15
private theorem box34500_6_gram13_checked : box34500_6_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram13_run box34500_6_gram13_left_eq box34500_6_gram13_right_eq box34500_6_gram14_checked box34500_6_gram15_checked

def box34500_6_gram9 : Tree 11 := .split 0 0x0 0 7 (146347924167765) box34500_6_gram10 box34500_6_gram13
private theorem box34500_6_gram9_checked : box34500_6_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box34500_6_gram9_run box34500_6_gram9_left_eq box34500_6_gram9_right_eq box34500_6_gram10_checked box34500_6_gram13_checked

private theorem box34500_6_gram18_run : box34500_6_gram8_right.bind (run row34500Orientation.signs 0 0x0) = box34500_6_gram8_right :=
  run_from_zero row34500Orientation.signs 0 box34500_6_gram8_right

private def box34500_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram8_right 0 0 0 7 (146347924167765) false).map Grid.toRows)
private def box34500_6_gram18_left : Option (Grid 11) := box34500_6_gram18_leftRows.map Grid.ofRows
private theorem box34500_6_gram18_left_eq : splitChild? row34500Orientation.signs box34500_6_gram8_right 0 0 0 7 (146347924167765) false = box34500_6_gram18_left := by decide +kernel

private def box34500_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram8_right 0 0 0 7 (146347924167765) true).map Grid.toRows)
private def box34500_6_gram18_right : Option (Grid 11) := box34500_6_gram18_rightRows.map Grid.ofRows
private theorem box34500_6_gram18_right_eq : splitChild? row34500Orientation.signs box34500_6_gram8_right 0 0 0 7 (146347924167765) true = box34500_6_gram18_right := by decide +kernel

private def box34500_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram18_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_6_gram19_run0 : Option (Grid 11) := box34500_6_gram19_run0Rows.map Grid.ofRows
private theorem box34500_6_gram19_run0_eq : (box34500_6_gram18_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_6_gram19_run0 := by decide +kernel

private theorem box34500_6_gram19_run : box34500_6_gram18_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_6_gram19_run0 :=
  box34500_6_gram19_run0_eq

private def box34500_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram19_run0 0 0 4 7 (-44590193718658) false).map Grid.toRows)
private def box34500_6_gram19_left : Option (Grid 11) := box34500_6_gram19_leftRows.map Grid.ofRows
private theorem box34500_6_gram19_left_eq : splitChild? row34500Orientation.signs box34500_6_gram19_run0 0 0 4 7 (-44590193718658) false = box34500_6_gram19_left := by decide +kernel

private def box34500_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram19_run0 0 0 4 7 (-44590193718658) true).map Grid.toRows)
private def box34500_6_gram19_right : Option (Grid 11) := box34500_6_gram19_rightRows.map Grid.ofRows
private theorem box34500_6_gram19_right_eq : splitChild? row34500Orientation.signs box34500_6_gram19_run0 0 0 4 7 (-44590193718658) true = box34500_6_gram19_right := by decide +kernel

private def box34500_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram19_left.bind (run row34500Orientation.signs 6 0x907474907094907292744270))).map Grid.toRows)
private def box34500_6_gram20_run0 : Option (Grid 11) := box34500_6_gram20_run0Rows.map Grid.ofRows
private theorem box34500_6_gram20_run0_eq : (box34500_6_gram19_left.bind (run row34500Orientation.signs 6 0x907474907094907292744270)) = box34500_6_gram20_run0 := by decide +kernel

private theorem box34500_6_gram20_run : box34500_6_gram19_left.bind (run row34500Orientation.signs 6 0x907474907094907292744270) = box34500_6_gram20_run0 :=
  box34500_6_gram20_run0_eq

def box34500_6_gram20 : Tree 11 := .close 6 0x907474907094907292744270
private theorem box34500_6_gram20_checked : box34500_6_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram20_run (by decide +kernel)

private def box34500_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram19_right.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a165657461745293809385435491867182717621218098709840914032108043917290728271218084708270529792748043847175418041847042707140))).map Grid.toRows)
private def box34500_6_gram21_run0 : Option (Grid 11) := box34500_6_gram21_run0Rows.map Grid.ofRows
private theorem box34500_6_gram21_run0_eq : (box34500_6_gram19_right.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a165657461745293809385435491867182717621218098709840914032108043917290728271218084708270529792748043847175418041847042707140)) = box34500_6_gram21_run0 := by decide +kernel

private def box34500_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram21_run0.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a1656574617452938093854354918671827176212180987098409140321080439172907282712180847082705297))).map Grid.toRows)
private def box34500_6_gram21_run8 : Option (Grid 11) := box34500_6_gram21_run8Rows.map Grid.ofRows
private theorem box34500_6_gram21_run8_eq : (box34500_6_gram21_run0.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a1656574617452938093854354918671827176212180987098409140321080439172907282712180847082705297)) = box34500_6_gram21_run8 := by decide +kernel

private def box34500_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram21_run8.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a16565746174529380938543549186718271762121809870984091403210))).map Grid.toRows)
private def box34500_6_gram21_run16 : Option (Grid 11) := box34500_6_gram21_run16Rows.map Grid.ofRows
private theorem box34500_6_gram21_run16_eq : (box34500_6_gram21_run8.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a16565746174529380938543549186718271762121809870984091403210)) = box34500_6_gram21_run16 := by decide +kernel

private def box34500_6_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram21_run16.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a165657461745293809385435491))).map Grid.toRows)
private def box34500_6_gram21_run24 : Option (Grid 11) := box34500_6_gram21_run24Rows.map Grid.ofRows
private theorem box34500_6_gram21_run24_eq : (box34500_6_gram21_run16.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218065a8a165657461745293809385435491)) = box34500_6_gram21_run24 := by decide +kernel

private def box34500_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram21_run24.bind (run row34500Orientation.signs 7 0xa162a152a2818271a26152612180))).map Grid.toRows)
private def box34500_6_gram21_run32 : Option (Grid 11) := box34500_6_gram21_run32Rows.map Grid.ofRows
private theorem box34500_6_gram21_run32_eq : (box34500_6_gram21_run24.bind (run row34500Orientation.signs 7 0xa162a152a2818271a26152612180)) = box34500_6_gram21_run32 := by decide +kernel

private theorem box34500_6_gram21_run : box34500_6_gram19_right.bind (run row34500Orientation.signs 39 0xa162a152a2818271a2615261218065a8a165657461745293809385435491867182717621218098709840914032108043917290728271218084708270529792748043847175418041847042707140) = box34500_6_gram21_run32 :=
  run_from_eq row34500Orientation.signs 8 31 0xa162a152a2818271a2615261218065a8a165657461745293809385435491867182717621218098709840914032108043917290728271218084708270529792748043847175418041847042707140 box34500_6_gram21_run0_eq (run_from_eq row34500Orientation.signs 8 23 0xa162a152a2818271a2615261218065a8a1656574617452938093854354918671827176212180987098409140321080439172907282712180847082705297 box34500_6_gram21_run8_eq (run_from_eq row34500Orientation.signs 8 15 0xa162a152a2818271a2615261218065a8a16565746174529380938543549186718271762121809870984091403210 box34500_6_gram21_run16_eq (run_from_eq row34500Orientation.signs 8 7 0xa162a152a2818271a2615261218065a8a165657461745293809385435491 box34500_6_gram21_run24_eq (box34500_6_gram21_run32_eq))))

def box34500_6_gram21 : Tree 11 := .close 39 0xa162a152a2818271a2615261218065a8a165657461745293809385435491867182717621218098709840914032108043917290728271218084708270529792748043847175418041847042707140
private theorem box34500_6_gram21_checked : box34500_6_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box34500_6_gram21_run (by decide +kernel)

def box34500_6_gram19 : Tree 11 := .split 1 0x7130 4 7 (-44590193718658) box34500_6_gram20 box34500_6_gram21
private theorem box34500_6_gram19_checked : box34500_6_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box34500_6_gram19_run box34500_6_gram19_left_eq box34500_6_gram19_right_eq box34500_6_gram20_checked box34500_6_gram21_checked

private def box34500_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram18_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_6_gram22_run0 : Option (Grid 11) := box34500_6_gram22_run0Rows.map Grid.ofRows
private theorem box34500_6_gram22_run0_eq : (box34500_6_gram18_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_6_gram22_run0 := by decide +kernel

private theorem box34500_6_gram22_run : box34500_6_gram18_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_6_gram22_run0 :=
  box34500_6_gram22_run0_eq

private def box34500_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram22_run0 0 0 4 7 (-44590193718658) false).map Grid.toRows)
private def box34500_6_gram22_left : Option (Grid 11) := box34500_6_gram22_leftRows.map Grid.ofRows
private theorem box34500_6_gram22_left_eq : splitChild? row34500Orientation.signs box34500_6_gram22_run0 0 0 4 7 (-44590193718658) false = box34500_6_gram22_left := by decide +kernel

private def box34500_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram22_run0 0 0 4 7 (-44590193718658) true).map Grid.toRows)
private def box34500_6_gram22_right : Option (Grid 11) := box34500_6_gram22_rightRows.map Grid.ofRows
private theorem box34500_6_gram22_right_eq : splitChild? row34500Orientation.signs box34500_6_gram22_run0 0 0 4 7 (-44590193718658) true = box34500_6_gram22_right := by decide +kernel

private theorem box34500_6_gram23_run : box34500_6_gram22_left.bind (run row34500Orientation.signs 0 0x0) = box34500_6_gram22_left :=
  run_from_zero row34500Orientation.signs 0 box34500_6_gram22_left

private def box34500_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram22_left 0 0 0 7 (171787356780042) false).map Grid.toRows)
private def box34500_6_gram23_left : Option (Grid 11) := box34500_6_gram23_leftRows.map Grid.ofRows
private theorem box34500_6_gram23_left_eq : splitChild? row34500Orientation.signs box34500_6_gram22_left 0 0 0 7 (171787356780042) false = box34500_6_gram23_left := by decide +kernel

private def box34500_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram22_left 0 0 0 7 (171787356780042) true).map Grid.toRows)
private def box34500_6_gram23_right : Option (Grid 11) := box34500_6_gram23_rightRows.map Grid.ofRows
private theorem box34500_6_gram23_right_eq : splitChild? row34500Orientation.signs box34500_6_gram22_left 0 0 0 7 (171787356780042) true = box34500_6_gram23_right := by decide +kernel

private def box34500_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram23_left.bind (run row34500Orientation.signs 8 0x4097709474909074907290419176967492747642427071407130))).map Grid.toRows)
private def box34500_6_gram24_run0 : Option (Grid 11) := box34500_6_gram24_run0Rows.map Grid.ofRows
private theorem box34500_6_gram24_run0_eq : (box34500_6_gram23_left.bind (run row34500Orientation.signs 8 0x4097709474909074907290419176967492747642427071407130)) = box34500_6_gram24_run0 := by decide +kernel

private def box34500_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram24_run0.bind (run row34500Orientation.signs 5 0x40977094749090749072))).map Grid.toRows)
private def box34500_6_gram24_run8 : Option (Grid 11) := box34500_6_gram24_run8Rows.map Grid.ofRows
private theorem box34500_6_gram24_run8_eq : (box34500_6_gram24_run0.bind (run row34500Orientation.signs 5 0x40977094749090749072)) = box34500_6_gram24_run8 := by decide +kernel

private theorem box34500_6_gram24_run : box34500_6_gram23_left.bind (run row34500Orientation.signs 13 0x4097709474909074907290419176967492747642427071407130) = box34500_6_gram24_run8 :=
  run_from_eq row34500Orientation.signs 8 5 0x4097709474909074907290419176967492747642427071407130 box34500_6_gram24_run0_eq (box34500_6_gram24_run8_eq)

def box34500_6_gram24 : Tree 11 := .close 13 0x4097709474909074907290419176967492747642427071407130
private theorem box34500_6_gram24_checked : box34500_6_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram24_run (by decide +kernel)

private def box34500_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram23_right.bind (run row34500Orientation.signs 8 0x918798328271213032707340714071307320))).map Grid.toRows)
private def box34500_6_gram25_run0 : Option (Grid 11) := box34500_6_gram25_run0Rows.map Grid.ofRows
private theorem box34500_6_gram25_run0_eq : (box34500_6_gram23_right.bind (run row34500Orientation.signs 8 0x918798328271213032707340714071307320)) = box34500_6_gram25_run0 := by decide +kernel

private def box34500_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram25_run0.bind (run row34500Orientation.signs 1 0x9187))).map Grid.toRows)
private def box34500_6_gram25_run8 : Option (Grid 11) := box34500_6_gram25_run8Rows.map Grid.ofRows
private theorem box34500_6_gram25_run8_eq : (box34500_6_gram25_run0.bind (run row34500Orientation.signs 1 0x9187)) = box34500_6_gram25_run8 := by decide +kernel

private theorem box34500_6_gram25_run : box34500_6_gram23_right.bind (run row34500Orientation.signs 9 0x918798328271213032707340714071307320) = box34500_6_gram25_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x918798328271213032707340714071307320 box34500_6_gram25_run0_eq (box34500_6_gram25_run8_eq)

private def box34500_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram25_run8 0 0 4 7 (-70029626330935) false).map Grid.toRows)
private def box34500_6_gram25_left : Option (Grid 11) := box34500_6_gram25_leftRows.map Grid.ofRows
private theorem box34500_6_gram25_left_eq : splitChild? row34500Orientation.signs box34500_6_gram25_run8 0 0 4 7 (-70029626330935) false = box34500_6_gram25_left := by decide +kernel

private def box34500_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_6_gram25_run8 0 0 4 7 (-70029626330935) true).map Grid.toRows)
private def box34500_6_gram25_right : Option (Grid 11) := box34500_6_gram25_rightRows.map Grid.ofRows
private theorem box34500_6_gram25_right_eq : splitChild? row34500Orientation.signs box34500_6_gram25_run8 0 0 4 7 (-70029626330935) true = box34500_6_gram25_right := by decide +kernel

private def box34500_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram25_left.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a781762121807340914065a8a186a165759470949074854380436591549186718471934190417621213071949674917476424270327073407140))).map Grid.toRows)
private def box34500_6_gram26_run0 : Option (Grid 11) := box34500_6_gram26_run0Rows.map Grid.ofRows
private theorem box34500_6_gram26_run0_eq : (box34500_6_gram25_left.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a781762121807340914065a8a186a165759470949074854380436591549186718471934190417621213071949674917476424270327073407140)) = box34500_6_gram26_run0 := by decide +kernel

private def box34500_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram26_run0.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a781762121807340914065a8a186a1657594709490748543804365915491867184719341904176212130))).map Grid.toRows)
private def box34500_6_gram26_run8 : Option (Grid 11) := box34500_6_gram26_run8Rows.map Grid.ofRows
private theorem box34500_6_gram26_run8_eq : (box34500_6_gram26_run0.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a781762121807340914065a8a186a1657594709490748543804365915491867184719341904176212130)) = box34500_6_gram26_run8 := by decide +kernel

private def box34500_6_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram26_run8.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a781762121807340914065a8a186a16575947094907485438043))).map Grid.toRows)
private def box34500_6_gram26_run16 : Option (Grid 11) := box34500_6_gram26_run16Rows.map Grid.ofRows
private theorem box34500_6_gram26_run16_eq : (box34500_6_gram26_run8.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a781762121807340914065a8a186a16575947094907485438043)) = box34500_6_gram26_run16 := by decide +kernel

private def box34500_6_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram26_run16.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a7817621218073409140))).map Grid.toRows)
private def box34500_6_gram26_run24 : Option (Grid 11) := box34500_6_gram26_run24Rows.map Grid.ofRows
private theorem box34500_6_gram26_run24_eq : (box34500_6_gram26_run16.bind (run row34500Orientation.signs 8 0x61a56574759376a15491a7817621218073409140)) = box34500_6_gram26_run24 := by decide +kernel

private def box34500_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram26_run24.bind (run row34500Orientation.signs 2 0x61a56574))).map Grid.toRows)
private def box34500_6_gram26_run32 : Option (Grid 11) := box34500_6_gram26_run32Rows.map Grid.ofRows
private theorem box34500_6_gram26_run32_eq : (box34500_6_gram26_run24.bind (run row34500Orientation.signs 2 0x61a56574)) = box34500_6_gram26_run32 := by decide +kernel

private theorem box34500_6_gram26_run : box34500_6_gram25_left.bind (run row34500Orientation.signs 34 0x61a56574759376a15491a781762121807340914065a8a186a165759470949074854380436591549186718471934190417621213071949674917476424270327073407140) = box34500_6_gram26_run32 :=
  run_from_eq row34500Orientation.signs 8 26 0x61a56574759376a15491a781762121807340914065a8a186a165759470949074854380436591549186718471934190417621213071949674917476424270327073407140 box34500_6_gram26_run0_eq (run_from_eq row34500Orientation.signs 8 18 0x61a56574759376a15491a781762121807340914065a8a186a1657594709490748543804365915491867184719341904176212130 box34500_6_gram26_run8_eq (run_from_eq row34500Orientation.signs 8 10 0x61a56574759376a15491a781762121807340914065a8a186a16575947094907485438043 box34500_6_gram26_run16_eq (run_from_eq row34500Orientation.signs 8 2 0x61a56574759376a15491a7817621218073409140 box34500_6_gram26_run24_eq (box34500_6_gram26_run32_eq))))

def box34500_6_gram26 : Tree 11 := .close 34 0x61a56574759376a15491a781762121807340914065a8a186a165759470949074854380436591549186718471934190417621213071949674917476424270327073407140
private theorem box34500_6_gram26_checked : box34500_6_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box34500_6_gram26_run (by decide +kernel)

private def box34500_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram25_right.bind (run row34500Orientation.signs 8 0x61a56574a182813254918271a26176212180917461748043847176217140))).map Grid.toRows)
private def box34500_6_gram27_run0 : Option (Grid 11) := box34500_6_gram27_run0Rows.map Grid.ofRows
private theorem box34500_6_gram27_run0_eq : (box34500_6_gram25_right.bind (run row34500Orientation.signs 8 0x61a56574a182813254918271a26176212180917461748043847176217140)) = box34500_6_gram27_run0 := by decide +kernel

private def box34500_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram27_run0.bind (run row34500Orientation.signs 7 0x61a56574a182813254918271a261))).map Grid.toRows)
private def box34500_6_gram27_run8 : Option (Grid 11) := box34500_6_gram27_run8Rows.map Grid.ofRows
private theorem box34500_6_gram27_run8_eq : (box34500_6_gram27_run0.bind (run row34500Orientation.signs 7 0x61a56574a182813254918271a261)) = box34500_6_gram27_run8 := by decide +kernel

private theorem box34500_6_gram27_run : box34500_6_gram25_right.bind (run row34500Orientation.signs 15 0x61a56574a182813254918271a26176212180917461748043847176217140) = box34500_6_gram27_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x61a56574a182813254918271a26176212180917461748043847176217140 box34500_6_gram27_run0_eq (box34500_6_gram27_run8_eq)

def box34500_6_gram27 : Tree 11 := .close 15 0x61a56574a182813254918271a26176212180917461748043847176217140
private theorem box34500_6_gram27_checked : box34500_6_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box34500_6_gram27_run (by decide +kernel)

def box34500_6_gram25 : Tree 11 := .split 9 0x918798328271213032707340714071307320 4 7 (-70029626330935) box34500_6_gram26 box34500_6_gram27
private theorem box34500_6_gram25_checked : box34500_6_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram25_run box34500_6_gram25_left_eq box34500_6_gram25_right_eq box34500_6_gram26_checked box34500_6_gram27_checked

def box34500_6_gram23 : Tree 11 := .split 0 0x0 0 7 (171787356780042) box34500_6_gram24 box34500_6_gram25
private theorem box34500_6_gram23_checked : box34500_6_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box34500_6_gram23_run box34500_6_gram23_left_eq box34500_6_gram23_right_eq box34500_6_gram24_checked box34500_6_gram25_checked

private def box34500_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram22_right.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a1864276927461748671827176212180827121604276607480438041734076206074607276428471734142707140))).map Grid.toRows)
private def box34500_6_gram28_run0 : Option (Grid 11) := box34500_6_gram28_run0Rows.map Grid.ofRows
private theorem box34500_6_gram28_run0_eq : (box34500_6_gram22_right.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a1864276927461748671827176212180827121604276607480438041734076206074607276428471734142707140)) = box34500_6_gram28_run0 := by decide +kernel

private def box34500_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run0.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a18642769274617486718271762121808271216042766074804380417340))).map Grid.toRows)
private def box34500_6_gram28_run8 : Option (Grid 11) := box34500_6_gram28_run8Rows.map Grid.ofRows
private theorem box34500_6_gram28_run8_eq : (box34500_6_gram28_run0.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a18642769274617486718271762121808271216042766074804380417340)) = box34500_6_gram28_run8 := by decide +kernel

private def box34500_6_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run8.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a186427692746174867182717621))).map Grid.toRows)
private def box34500_6_gram28_run16 : Option (Grid 11) := box34500_6_gram28_run16Rows.map Grid.ofRows
private theorem box34500_6_gram28_run16_eq : (box34500_6_gram28_run8.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a186427692746174867182717621)) = box34500_6_gram28_run16 := by decide +kernel

private def box34500_6_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run16.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a261))).map Grid.toRows)
private def box34500_6_gram28_run24 : Option (Grid 11) := box34500_6_gram28_run24Rows.map Grid.ofRows
private theorem box34500_6_gram28_run24_eq : (box34500_6_gram28_run16.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a261)) = box34500_6_gram28_run24 := by decide +kernel

private def box34500_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run24.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165))).map Grid.toRows)
private def box34500_6_gram28_run32 : Option (Grid 11) := box34500_6_gram28_run32Rows.map Grid.ofRows
private theorem box34500_6_gram28_run32_eq : (box34500_6_gram28_run24.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165)) = box34500_6_gram28_run32 := by decide +kernel

private def box34500_6_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run32.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072))).map Grid.toRows)
private def box34500_6_gram28_run40 : Option (Grid 11) := box34500_6_gram28_run40Rows.map Grid.ofRows
private theorem box34500_6_gram28_run40_eq : (box34500_6_gram28_run32.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072)) = box34500_6_gram28_run40 := by decide +kernel

private def box34500_6_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run40.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a1))).map Grid.toRows)
private def box34500_6_gram28_run48 : Option (Grid 11) := box34500_6_gram28_run48Rows.map Grid.ofRows
private theorem box34500_6_gram28_run48_eq : (box34500_6_gram28_run40.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a1)) = box34500_6_gram28_run48 := by decide +kernel

private def box34500_6_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run48.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1))).map Grid.toRows)
private def box34500_6_gram28_run56 : Option (Grid 11) := box34500_6_gram28_run56Rows.map Grid.ofRows
private theorem box34500_6_gram28_run56_eq : (box34500_6_gram28_run48.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1)) = box34500_6_gram28_run56 := by decide +kernel

private def box34500_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run56.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a2615261))).map Grid.toRows)
private def box34500_6_gram28_run64 : Option (Grid 11) := box34500_6_gram28_run64Rows.map Grid.ofRows
private theorem box34500_6_gram28_run64_eq : (box34500_6_gram28_run56.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a2615261)) = box34500_6_gram28_run64 := by decide +kernel

private def box34500_6_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run64.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a26185219640))).map Grid.toRows)
private def box34500_6_gram28_run72 : Option (Grid 11) := box34500_6_gram28_run72Rows.map Grid.ofRows
private theorem box34500_6_gram28_run72_eq : (box34500_6_gram28_run64.bind (run row34500Orientation.signs 8 0x3120328782a686a521a5a185659385a2a182a281a26185219640)) = box34500_6_gram28_run72 := by decide +kernel

private def box34500_6_gram28_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_6_gram28_run72.bind (run row34500Orientation.signs 5 0x3120328782a686a521a5))).map Grid.toRows)
private def box34500_6_gram28_run80 : Option (Grid 11) := box34500_6_gram28_run80Rows.map Grid.ofRows
private theorem box34500_6_gram28_run80_eq : (box34500_6_gram28_run72.bind (run row34500Orientation.signs 5 0x3120328782a686a521a5)) = box34500_6_gram28_run80 := by decide +kernel

private theorem box34500_6_gram28_run : box34500_6_gram22_right.bind (run row34500Orientation.signs 85 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a1864276927461748671827176212180827121604276607480438041734076206074607276428471734142707140) = box34500_6_gram28_run80 :=
  run_from_eq row34500Orientation.signs 8 77 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a1864276927461748671827176212180827121604276607480438041734076206074607276428471734142707140 box34500_6_gram28_run0_eq (run_from_eq row34500Orientation.signs 8 69 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a18642769274617486718271762121808271216042766074804380417340 box34500_6_gram28_run8_eq (run_from_eq row34500Orientation.signs 8 61 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a186427692746174867182717621 box34500_6_gram28_run16_eq (run_from_eq row34500Orientation.signs 8 53 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a261 box34500_6_gram28_run24_eq (run_from_eq row34500Orientation.signs 8 45 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165 box34500_6_gram28_run32_eq (run_from_eq row34500Orientation.signs 8 37 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072 box34500_6_gram28_run40_eq (run_from_eq row34500Orientation.signs 8 29 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a1 box34500_6_gram28_run48_eq (run_from_eq row34500Orientation.signs 8 21 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1 box34500_6_gram28_run56_eq (run_from_eq row34500Orientation.signs 8 13 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a2615261 box34500_6_gram28_run64_eq (run_from_eq row34500Orientation.signs 8 5 0x3120328782a686a521a5a185659385a2a182a281a26185219640 box34500_6_gram28_run72_eq (box34500_6_gram28_run80_eq))))))))))

def box34500_6_gram28 : Tree 11 := .close 85 0x3120328782a686a521a5a185659385a2a182a281a2618521964065a852a885a69072a15265a1a261526185216521a165617465935293925365a1526176219640634052976074a18265a186717561a261a16561746593a1829072607265a1a2617621964063403210a165927461746074a1829072607265a1a2617621a1864276927461748671827176212180827121604276607480438041734076206074607276428471734142707140
private theorem box34500_6_gram28_checked : box34500_6_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box34500_6_gram28_run (by decide +kernel)

def box34500_6_gram22 : Tree 11 := .split 2 0x71307320 4 7 (-44590193718658) box34500_6_gram23 box34500_6_gram28
private theorem box34500_6_gram22_checked : box34500_6_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram22_run box34500_6_gram22_left_eq box34500_6_gram22_right_eq box34500_6_gram23_checked box34500_6_gram28_checked

def box34500_6_gram18 : Tree 11 := .split 0 0x0 0 7 (146347924167765) box34500_6_gram19 box34500_6_gram22
private theorem box34500_6_gram18_checked : box34500_6_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram18_run box34500_6_gram18_left_eq box34500_6_gram18_right_eq box34500_6_gram19_checked box34500_6_gram22_checked

def box34500_6_gram8 : Tree 11 := .split 0 0x0 4 7 (-95469058943212) box34500_6_gram9 box34500_6_gram18
private theorem box34500_6_gram8_checked : box34500_6_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_6_gram8_run box34500_6_gram8_left_eq box34500_6_gram8_right_eq box34500_6_gram9_checked box34500_6_gram18_checked

def box34500_6_gram0 : Tree 11 := .split 6 0xa16554935093915390436041 0 7 (95469058943211) box34500_6_gram1 box34500_6_gram8
private theorem box34500_6_gram0_checked : box34500_6_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_6_start = true :=
  Tree.checkToFrom_split_eq box34500_6_gram0_run box34500_6_gram0_left_eq box34500_6_gram0_right_eq box34500_6_gram1_checked box34500_6_gram8_checked

def box34500_6 : CoherenceTree 11 := .box box34500_6_gram0

theorem box34500_6_checked : box34500_6.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (196796924326324, 197226789392319) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (196796924326324, 197226789392319)) (t := box34500_6_gram0)
    box34500_6_start_eq box34500_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
