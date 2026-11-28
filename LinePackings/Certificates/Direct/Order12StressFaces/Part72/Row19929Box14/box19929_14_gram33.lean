module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

/-! # Gram checks for row 19929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19929_14_gram33_run : box19929_14_gram19_right.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram19_right :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram19_right

private def box19929_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram19_right 0 0 0 7 (189701553138329) false).map Grid.toRows)
private def box19929_14_gram33_left : Option (Grid 12) := box19929_14_gram33_leftRows.map Grid.ofRows
private theorem box19929_14_gram33_left_eq : splitChild? row19929Orientation.signs box19929_14_gram19_right 0 0 0 7 (189701553138329) false = box19929_14_gram33_left := by decide +kernel

private def box19929_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram19_right 0 0 0 7 (189701553138329) true).map Grid.toRows)
private def box19929_14_gram33_right : Option (Grid 12) := box19929_14_gram33_rightRows.map Grid.ofRows
private theorem box19929_14_gram33_right_eq : splitChild? row19929Orientation.signs box19929_14_gram19_right 0 0 0 7 (189701553138329) true = box19929_14_gram33_right := by decide +kernel

private def box19929_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram33_left.bind (run row19929Orientation.signs 11 0x42109081408184718130908791749074807381707130))).map Grid.toRows)
private def box19929_14_gram34_run0 : Option (Grid 12) := box19929_14_gram34_run0Rows.map Grid.ofRows
private theorem box19929_14_gram34_run0_eq : (box19929_14_gram33_left.bind (run row19929Orientation.signs 11 0x42109081408184718130908791749074807381707130)) = box19929_14_gram34_run0 := by decide +kernel

private theorem box19929_14_gram34_run : box19929_14_gram33_left.bind (run row19929Orientation.signs 11 0x42109081408184718130908791749074807381707130) = box19929_14_gram34_run0 :=
  box19929_14_gram34_run0_eq

private def box19929_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram34_run0 0 0 0 10 (-76861999686861) false).map Grid.toRows)
private def box19929_14_gram34_left : Option (Grid 12) := box19929_14_gram34_leftRows.map Grid.ofRows
private theorem box19929_14_gram34_left_eq : splitChild? row19929Orientation.signs box19929_14_gram34_run0 0 0 0 10 (-76861999686861) false = box19929_14_gram34_left := by decide +kernel

private def box19929_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram34_run0 0 0 0 10 (-76861999686861) true).map Grid.toRows)
private def box19929_14_gram34_right : Option (Grid 12) := box19929_14_gram34_rightRows.map Grid.ofRows
private theorem box19929_14_gram34_right_eq : splitChild? row19929Orientation.signs box19929_14_gram34_run0 0 0 0 10 (-76861999686861) true = box19929_14_gram34_right := by decide +kernel

private def box19929_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram34_left.bind (run row19929Orientation.signs 11 0x6081618086b9b94061a4b4a0a13064a8a5b3b0a3a370))).map Grid.toRows)
private def box19929_14_gram35_run0 : Option (Grid 12) := box19929_14_gram35_run0Rows.map Grid.ofRows
private theorem box19929_14_gram35_run0_eq : (box19929_14_gram34_left.bind (run row19929Orientation.signs 11 0x6081618086b9b94061a4b4a0a13064a8a5b3b0a3a370)) = box19929_14_gram35_run0 := by decide +kernel

private theorem box19929_14_gram35_run : box19929_14_gram34_left.bind (run row19929Orientation.signs 11 0x6081618086b9b94061a4b4a0a13064a8a5b3b0a3a370) = box19929_14_gram35_run0 :=
  box19929_14_gram35_run0_eq

private def box19929_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram35_run0 0 0 0 7 (179702900882774) false).map Grid.toRows)
private def box19929_14_gram35_left : Option (Grid 12) := box19929_14_gram35_leftRows.map Grid.ofRows
private theorem box19929_14_gram35_left_eq : splitChild? row19929Orientation.signs box19929_14_gram35_run0 0 0 0 7 (179702900882774) false = box19929_14_gram35_left := by decide +kernel

private def box19929_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram35_run0 0 0 0 7 (179702900882774) true).map Grid.toRows)
private def box19929_14_gram35_right : Option (Grid 12) := box19929_14_gram35_rightRows.map Grid.ofRows
private theorem box19929_14_gram35_right_eq : splitChild? row19929Orientation.signs box19929_14_gram35_run0 0 0 0 7 (179702900882774) true = box19929_14_gram35_right := by decide +kernel

private def box19929_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram35_left.bind (run row19929Orientation.signs 32 0xa632a2414231632132a0a2402130632042a621a661a460a4a2b3a263b253437143a032a064806180a260632060a4a25360b26481608140818471a1806180a8708130a5b3b0a3b08380736032423163a043a0a3707130))).map Grid.toRows)
private def box19929_14_gram36_run0 : Option (Grid 12) := box19929_14_gram36_run0Rows.map Grid.ofRows
private theorem box19929_14_gram36_run0_eq : (box19929_14_gram35_left.bind (run row19929Orientation.signs 32 0xa632a2414231632132a0a2402130632042a621a661a460a4a2b3a263b253437143a032a064806180a260632060a4a25360b26481608140818471a1806180a8708130a5b3b0a3b08380736032423163a043a0a3707130)) = box19929_14_gram36_run0 := by decide +kernel

private def box19929_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram36_run0.bind (run row19929Orientation.signs 11 0xa632a2414231632132a0a2402130632042a621a661a4))).map Grid.toRows)
private def box19929_14_gram36_run32 : Option (Grid 12) := box19929_14_gram36_run32Rows.map Grid.ofRows
private theorem box19929_14_gram36_run32_eq : (box19929_14_gram36_run0.bind (run row19929Orientation.signs 11 0xa632a2414231632132a0a2402130632042a621a661a4)) = box19929_14_gram36_run32 := by decide +kernel

private theorem box19929_14_gram36_run : box19929_14_gram35_left.bind (run row19929Orientation.signs 43 0xa632a2414231632132a0a2402130632042a621a661a460a4a2b3a263b253437143a032a064806180a260632060a4a25360b26481608140818471a1806180a8708130a5b3b0a3b08380736032423163a043a0a3707130) = box19929_14_gram36_run32 :=
  run_from_eq row19929Orientation.signs 32 11 0xa632a2414231632132a0a2402130632042a621a661a460a4a2b3a263b253437143a032a064806180a260632060a4a25360b26481608140818471a1806180a8708130a5b3b0a3b08380736032423163a043a0a3707130 box19929_14_gram36_run0_eq (box19929_14_gram36_run32_eq)

def box19929_14_gram36 : Tree 12 := .close 43 0xa632a2414231632132a0a2402130632042a621a661a460a4a2b3a263b253437143a032a064806180a260632060a4a25360b26481608140818471a1806180a8708130a5b3b0a3b08380736032423163a043a0a3707130
private theorem box19929_14_gram36_checked : box19929_14_gram36.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram36_run (by decide +kernel)

private def box19929_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram35_right.bind (run row19929Orientation.signs 32 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180a260632060a4b253a25360b264819081608184714231403132a06180b940a130813061a4a5b3a2b3b0a38073a253603264818471437163a043a0a37072307130))).map Grid.toRows)
private def box19929_14_gram37_run0 : Option (Grid 12) := box19929_14_gram37_run0Rows.map Grid.ofRows
private theorem box19929_14_gram37_run0_eq : (box19929_14_gram35_right.bind (run row19929Orientation.signs 32 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180a260632060a4b253a25360b264819081608184714231403132a06180b940a130813061a4a5b3a2b3b0a38073a253603264818471437163a043a0a37072307130)) = box19929_14_gram37_run0 := by decide +kernel

private def box19929_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram37_run0.bind (run row19929Orientation.signs 32 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180))).map Grid.toRows)
private def box19929_14_gram37_run32 : Option (Grid 12) := box19929_14_gram37_run32Rows.map Grid.ofRows
private theorem box19929_14_gram37_run32_eq : (box19929_14_gram37_run0.bind (run row19929Orientation.signs 32 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180)) = box19929_14_gram37_run32 := by decide +kernel

private def box19929_14_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram37_run32.bind (run row19929Orientation.signs 2 0xa07474a2))).map Grid.toRows)
private def box19929_14_gram37_run64 : Option (Grid 12) := box19929_14_gram37_run64Rows.map Grid.ofRows
private theorem box19929_14_gram37_run64_eq : (box19929_14_gram37_run32.bind (run row19929Orientation.signs 2 0xa07474a2)) = box19929_14_gram37_run64 := by decide +kernel

private theorem box19929_14_gram37_run : box19929_14_gram35_right.bind (run row19929Orientation.signs 66 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180a260632060a4b253a25360b264819081608184714231403132a06180b940a130813061a4a5b3a2b3b0a38073a253603264818471437163a043a0a37072307130) = box19929_14_gram37_run64 :=
  run_from_eq row19929Orientation.signs 32 34 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180a260632060a4b253a25360b264819081608184714231403132a06180b940a130813061a4a5b3a2b3b0a38073a253603264818471437163a043a0a37072307130 box19929_14_gram37_run0_eq (run_from_eq row19929Orientation.signs 32 2 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180 box19929_14_gram37_run32_eq (box19929_14_gram37_run64_eq))

def box19929_14_gram37 : Tree 12 := .close 66 0xa07474a2a0627432608142717261743140318621432176a072a032a0a2408240213086b942a621a661a460a4a2b38273a263b25360b2613274a063a032a0b98064806180a260632060a4b253a25360b264819081608184714231403132a06180b940a130813061a4a5b3a2b3b0a38073a253603264818471437163a043a0a37072307130
private theorem box19929_14_gram37_checked : box19929_14_gram37.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram37_run (by decide +kernel)

def box19929_14_gram35 : Tree 12 := .split 11 0x6081618086b9b94061a4b4a0a13064a8a5b3b0a3a370 0 7 (179702900882774) box19929_14_gram36 box19929_14_gram37
private theorem box19929_14_gram35_checked : box19929_14_gram35.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram35_run box19929_14_gram35_left_eq box19929_14_gram35_right_eq box19929_14_gram36_checked box19929_14_gram37_checked

private def box19929_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram34_right.bind (run row19929Orientation.signs 9 0x61806052608161a450a3a13064a8a5b3a370))).map Grid.toRows)
private def box19929_14_gram38_run0 : Option (Grid 12) := box19929_14_gram38_run0Rows.map Grid.ofRows
private theorem box19929_14_gram38_run0_eq : (box19929_14_gram34_right.bind (run row19929Orientation.signs 9 0x61806052608161a450a3a13064a8a5b3a370)) = box19929_14_gram38_run0 := by decide +kernel

private theorem box19929_14_gram38_run : box19929_14_gram34_right.bind (run row19929Orientation.signs 9 0x61806052608161a450a3a13064a8a5b3a370) = box19929_14_gram38_run0 :=
  box19929_14_gram38_run0_eq

private def box19929_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram38_run0 0 0 0 7 (179702900882774) false).map Grid.toRows)
private def box19929_14_gram38_left : Option (Grid 12) := box19929_14_gram38_leftRows.map Grid.ofRows
private theorem box19929_14_gram38_left_eq : splitChild? row19929Orientation.signs box19929_14_gram38_run0 0 0 0 7 (179702900882774) false = box19929_14_gram38_left := by decide +kernel

private def box19929_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram38_run0 0 0 0 7 (179702900882774) true).map Grid.toRows)
private def box19929_14_gram38_right : Option (Grid 12) := box19929_14_gram38_rightRows.map Grid.ofRows
private theorem box19929_14_gram38_right_eq : splitChild? row19929Orientation.signs box19929_14_gram38_run0 0 0 0 7 (179702900882774) true = box19929_14_gram38_right := by decide +kernel

private def box19929_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram38_left.bind (run row19929Orientation.signs 25 0xa16561a4a532653264a063a032a06180a260632060a4a25360b260526481408184716180a1308130b0a350a38073a3707130))).map Grid.toRows)
private def box19929_14_gram39_run0 : Option (Grid 12) := box19929_14_gram39_run0Rows.map Grid.ofRows
private theorem box19929_14_gram39_run0_eq : (box19929_14_gram38_left.bind (run row19929Orientation.signs 25 0xa16561a4a532653264a063a032a06180a260632060a4a25360b260526481408184716180a1308130b0a350a38073a3707130)) = box19929_14_gram39_run0 := by decide +kernel

private theorem box19929_14_gram39_run : box19929_14_gram38_left.bind (run row19929Orientation.signs 25 0xa16561a4a532653264a063a032a06180a260632060a4a25360b260526481408184716180a1308130b0a350a38073a3707130) = box19929_14_gram39_run0 :=
  box19929_14_gram39_run0_eq

def box19929_14_gram39 : Tree 12 := .close 25 0xa16561a4a532653264a063a032a06180a260632060a4a25360b260526481408184716180a1308130b0a350a38073a3707130
private theorem box19929_14_gram39_checked : box19929_14_gram39.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram39_run (by decide +kernel)

private def box19929_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram38_right.bind (run row19929Orientation.signs 31 0xa16561a4a5b3a532653264a063a032a06180a260632060a460b2605264818471403186a0a830813060a4b0a350a38073648140818471437143a0a3707130))).map Grid.toRows)
private def box19929_14_gram40_run0 : Option (Grid 12) := box19929_14_gram40_run0Rows.map Grid.ofRows
private theorem box19929_14_gram40_run0_eq : (box19929_14_gram38_right.bind (run row19929Orientation.signs 31 0xa16561a4a5b3a532653264a063a032a06180a260632060a460b2605264818471403186a0a830813060a4b0a350a38073648140818471437143a0a3707130)) = box19929_14_gram40_run0 := by decide +kernel

private theorem box19929_14_gram40_run : box19929_14_gram38_right.bind (run row19929Orientation.signs 31 0xa16561a4a5b3a532653264a063a032a06180a260632060a460b2605264818471403186a0a830813060a4b0a350a38073648140818471437143a0a3707130) = box19929_14_gram40_run0 :=
  box19929_14_gram40_run0_eq

def box19929_14_gram40 : Tree 12 := .close 31 0xa16561a4a5b3a532653264a063a032a06180a260632060a460b2605264818471403186a0a830813060a4b0a350a38073648140818471437143a0a3707130
private theorem box19929_14_gram40_checked : box19929_14_gram40.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram40_run (by decide +kernel)

def box19929_14_gram38 : Tree 12 := .split 9 0x61806052608161a450a3a13064a8a5b3a370 0 7 (179702900882774) box19929_14_gram39 box19929_14_gram40
private theorem box19929_14_gram38_checked : box19929_14_gram38.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram38_run box19929_14_gram38_left_eq box19929_14_gram38_right_eq box19929_14_gram39_checked box19929_14_gram40_checked

def box19929_14_gram34 : Tree 12 := .split 11 0x42109081408184718130908791749074807381707130 0 10 (-76861999686861) box19929_14_gram35 box19929_14_gram38
private theorem box19929_14_gram34_checked : box19929_14_gram34.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram34_run box19929_14_gram34_left_eq box19929_14_gram34_right_eq box19929_14_gram35_checked box19929_14_gram38_checked

private def box19929_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram33_right.bind (run row19929Orientation.signs 32 0xa387a873a387b0a370a3a8738073a830a38761a4a5b370a3a873a0734081847164a8a387a873a830a130a387a873a073a8304210a3874381a830813090748273807381707130))).map Grid.toRows)
private def box19929_14_gram41_run0 : Option (Grid 12) := box19929_14_gram41_run0Rows.map Grid.ofRows
private theorem box19929_14_gram41_run0_eq : (box19929_14_gram33_right.bind (run row19929Orientation.signs 32 0xa387a873a387b0a370a3a8738073a830a38761a4a5b370a3a873a0734081847164a8a387a873a830a130a387a873a073a8304210a3874381a830813090748273807381707130)) = box19929_14_gram41_run0 := by decide +kernel

private def box19929_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram41_run0.bind (run row19929Orientation.signs 3 0xa387a873a387))).map Grid.toRows)
private def box19929_14_gram41_run32 : Option (Grid 12) := box19929_14_gram41_run32Rows.map Grid.ofRows
private theorem box19929_14_gram41_run32_eq : (box19929_14_gram41_run0.bind (run row19929Orientation.signs 3 0xa387a873a387)) = box19929_14_gram41_run32 := by decide +kernel

private theorem box19929_14_gram41_run : box19929_14_gram33_right.bind (run row19929Orientation.signs 35 0xa387a873a387b0a370a3a8738073a830a38761a4a5b370a3a873a0734081847164a8a387a873a830a130a387a873a073a8304210a3874381a830813090748273807381707130) = box19929_14_gram41_run32 :=
  run_from_eq row19929Orientation.signs 32 3 0xa387a873a387b0a370a3a8738073a830a38761a4a5b370a3a873a0734081847164a8a387a873a830a130a387a873a073a8304210a3874381a830813090748273807381707130 box19929_14_gram41_run0_eq (box19929_14_gram41_run32_eq)

private def box19929_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram41_run32 0 0 0 10 (-80182687336886) false).map Grid.toRows)
private def box19929_14_gram41_left : Option (Grid 12) := box19929_14_gram41_leftRows.map Grid.ofRows
private theorem box19929_14_gram41_left_eq : splitChild? row19929Orientation.signs box19929_14_gram41_run32 0 0 0 10 (-80182687336886) false = box19929_14_gram41_left := by decide +kernel

private def box19929_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram41_run32 0 0 0 10 (-80182687336886) true).map Grid.toRows)
private def box19929_14_gram41_right : Option (Grid 12) := box19929_14_gram41_rightRows.map Grid.ofRows
private theorem box19929_14_gram41_right_eq : splitChild? row19929Orientation.signs box19929_14_gram41_run32 0 0 0 10 (-80182687336886) true = box19929_14_gram41_right := by decide +kernel

private def box19929_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram41_left.bind (run row19929Orientation.signs 32 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a061808130713086b9a387a5b3a2b3b0a370a3a8738073b253a25360b232a0b940a387908761a4a5b3a2b3b0a370a3a8738073a253603240818471b4a063a0a830a13081307130))).map Grid.toRows)
private def box19929_14_gram42_run0 : Option (Grid 12) := box19929_14_gram42_run0Rows.map Grid.ofRows
private theorem box19929_14_gram42_run0_eq : (box19929_14_gram41_left.bind (run row19929Orientation.signs 32 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a061808130713086b9a387a5b3a2b3b0a370a3a8738073b253a25360b232a0b940a387908761a4a5b3a2b3b0a370a3a8738073a253603240818471b4a063a0a830a13081307130)) = box19929_14_gram42_run0 := by decide +kernel

private def box19929_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram42_run0.bind (run row19929Orientation.signs 32 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a0618081307130))).map Grid.toRows)
private def box19929_14_gram42_run32 : Option (Grid 12) := box19929_14_gram42_run32Rows.map Grid.ofRows
private theorem box19929_14_gram42_run32_eq : (box19929_14_gram42_run0.bind (run row19929Orientation.signs 32 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a0618081307130)) = box19929_14_gram42_run32 := by decide +kernel

private def box19929_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram42_run32.bind (run row19929Orientation.signs 19 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b253))).map Grid.toRows)
private def box19929_14_gram42_run64 : Option (Grid 12) := box19929_14_gram42_run64Rows.map Grid.ofRows
private theorem box19929_14_gram42_run64_eq : (box19929_14_gram42_run32.bind (run row19929Orientation.signs 19 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b253)) = box19929_14_gram42_run64 := by decide +kernel

private theorem box19929_14_gram42_run : box19929_14_gram41_left.bind (run row19929Orientation.signs 83 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a061808130713086b9a387a5b3a2b3b0a370a3a8738073b253a25360b232a0b940a387908761a4a5b3a2b3b0a370a3a8738073a253603240818471b4a063a0a830a13081307130) = box19929_14_gram42_run64 :=
  run_from_eq row19929Orientation.signs 32 51 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a061808130713086b9a387a5b3a2b3b0a370a3a8738073b253a25360b232a0b940a387908761a4a5b3a2b3b0a370a3a8738073a253603240818471b4a063a0a830a13081307130 box19929_14_gram42_run0_eq (run_from_eq row19929Orientation.signs 32 19 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a0618081307130 box19929_14_gram42_run32_eq (box19929_14_gram42_run64_eq))

def box19929_14_gram42 : Tree 12 := .close 83 0xa073a342a2614231432132a0a240a13021306120a38742a621a661a460a4a2b3a873a263b25360b261526532408184714371423164a032a0a260a1308130713021306320a38760a4b0a370a3a8738073b253a25360b2648160814081847132a061808130713086b9a387a5b3a2b3b0a370a3a8738073b253a25360b232a0b940a387908761a4a5b3a2b3b0a370a3a8738073a253603240818471b4a063a0a830a13081307130
private theorem box19929_14_gram42_checked : box19929_14_gram42.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram42_run (by decide +kernel)

private def box19929_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram41_right.bind (run row19929Orientation.signs 32 0xa0626081862182a06180a24042a640a661a460a4a0738073a263a25360b2b062605263a14231403186a064a043a0a13064a8a38761a460a4a5b3b0a370a350a3a873a073608140818471437186a0a830a1307130))).map Grid.toRows)
private def box19929_14_gram43_run0 : Option (Grid 12) := box19929_14_gram43_run0Rows.map Grid.ofRows
private theorem box19929_14_gram43_run0_eq : (box19929_14_gram41_right.bind (run row19929Orientation.signs 32 0xa0626081862182a06180a24042a640a661a460a4a0738073a263a25360b2b062605263a14231403186a064a043a0a13064a8a38761a460a4a5b3b0a370a350a3a873a073608140818471437186a0a830a1307130)) = box19929_14_gram43_run0 := by decide +kernel

private def box19929_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram43_run0.bind (run row19929Orientation.signs 10 0xa0626081862182a06180a24042a640a661a460a4))).map Grid.toRows)
private def box19929_14_gram43_run32 : Option (Grid 12) := box19929_14_gram43_run32Rows.map Grid.ofRows
private theorem box19929_14_gram43_run32_eq : (box19929_14_gram43_run0.bind (run row19929Orientation.signs 10 0xa0626081862182a06180a24042a640a661a460a4)) = box19929_14_gram43_run32 := by decide +kernel

private theorem box19929_14_gram43_run : box19929_14_gram41_right.bind (run row19929Orientation.signs 42 0xa0626081862182a06180a24042a640a661a460a4a0738073a263a25360b2b062605263a14231403186a064a043a0a13064a8a38761a460a4a5b3b0a370a350a3a873a073608140818471437186a0a830a1307130) = box19929_14_gram43_run32 :=
  run_from_eq row19929Orientation.signs 32 10 0xa0626081862182a06180a24042a640a661a460a4a0738073a263a25360b2b062605263a14231403186a064a043a0a13064a8a38761a460a4a5b3b0a370a350a3a873a073608140818471437186a0a830a1307130 box19929_14_gram43_run0_eq (box19929_14_gram43_run32_eq)

def box19929_14_gram43 : Tree 12 := .close 42 0xa0626081862182a06180a24042a640a661a460a4a0738073a263a25360b2b062605263a14231403186a064a043a0a13064a8a38761a460a4a5b3b0a370a350a3a873a073608140818471437186a0a830a1307130
private theorem box19929_14_gram43_checked : box19929_14_gram43.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram43_run (by decide +kernel)

def box19929_14_gram41 : Tree 12 := .split 35 0xa387a873a387b0a370a3a8738073a830a38761a4a5b370a3a873a0734081847164a8a387a873a830a130a387a873a073a8304210a3874381a830813090748273807381707130 0 10 (-80182687336886) box19929_14_gram42 box19929_14_gram43
private theorem box19929_14_gram41_checked : box19929_14_gram41.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram41_run box19929_14_gram41_left_eq box19929_14_gram41_right_eq box19929_14_gram42_checked box19929_14_gram43_checked

def box19929_14_gram33 : Tree 12 := .split 0 0x0 0 7 (189701553138329) box19929_14_gram34 box19929_14_gram41
theorem box19929_14_gram33_checked : box19929_14_gram33.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram33_run box19929_14_gram33_left_eq box19929_14_gram33_right_eq box19929_14_gram34_checked box19929_14_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
