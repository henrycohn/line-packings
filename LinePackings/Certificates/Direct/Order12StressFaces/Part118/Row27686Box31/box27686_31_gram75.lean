module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram75_run : box27686_31_gram37_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram37_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram37_right

private def box27686_31_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram37_right 0 0 1 10 (75244292508352) false).map Grid.toRows)
private def box27686_31_gram75_left : Option (Grid 12) := box27686_31_gram75_leftRows.map Grid.ofRows
private theorem box27686_31_gram75_left_eq : splitChild? row27686Orientation.signs box27686_31_gram37_right 0 0 1 10 (75244292508352) false = box27686_31_gram75_left := by decide +kernel

private def box27686_31_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram37_right 0 0 1 10 (75244292508352) true).map Grid.toRows)
private def box27686_31_gram75_right : Option (Grid 12) := box27686_31_gram75_rightRows.map Grid.ofRows
private theorem box27686_31_gram75_right_eq : splitChild? row27686Orientation.signs box27686_31_gram37_right 0 0 1 10 (75244292508352) true = box27686_31_gram75_right := by decide +kernel

private theorem box27686_31_gram76_run : box27686_31_gram75_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram75_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram75_left

private def box27686_31_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram75_left 0 0 1 7 (-158923212244651) false).map Grid.toRows)
private def box27686_31_gram76_left : Option (Grid 12) := box27686_31_gram76_leftRows.map Grid.ofRows
private theorem box27686_31_gram76_left_eq : splitChild? row27686Orientation.signs box27686_31_gram75_left 0 0 1 7 (-158923212244651) false = box27686_31_gram76_left := by decide +kernel

private def box27686_31_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram75_left 0 0 1 7 (-158923212244651) true).map Grid.toRows)
private def box27686_31_gram76_right : Option (Grid 12) := box27686_31_gram76_rightRows.map Grid.ofRows
private theorem box27686_31_gram76_right_eq : splitChild? row27686Orientation.signs box27686_31_gram75_left 0 0 1 7 (-158923212244651) true = box27686_31_gram76_right := by decide +kernel

private def box27686_31_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram76_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_31_gram77_run0 : Option (Grid 12) := box27686_31_gram77_run0Rows.map Grid.ofRows
private theorem box27686_31_gram77_run0_eq : (box27686_31_gram76_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_31_gram77_run0 := by decide +kernel

private theorem box27686_31_gram77_run : box27686_31_gram76_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_31_gram77_run0 :=
  box27686_31_gram77_run0_eq

def box27686_31_gram77 : Tree 12 := .close 2 0x517275a1
private theorem box27686_31_gram77_checked : box27686_31_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram77_run (by decide +kernel)

private theorem box27686_31_gram78_run : box27686_31_gram76_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram76_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram76_right

private def box27686_31_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram76_right 0 0 3 7 (-1196154629920) false).map Grid.toRows)
private def box27686_31_gram78_left : Option (Grid 12) := box27686_31_gram78_leftRows.map Grid.ofRows
private theorem box27686_31_gram78_left_eq : splitChild? row27686Orientation.signs box27686_31_gram76_right 0 0 3 7 (-1196154629920) false = box27686_31_gram78_left := by decide +kernel

private def box27686_31_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram76_right 0 0 3 7 (-1196154629920) true).map Grid.toRows)
private def box27686_31_gram78_right : Option (Grid 12) := box27686_31_gram78_rightRows.map Grid.ofRows
private theorem box27686_31_gram78_right_eq : splitChild? row27686Orientation.signs box27686_31_gram76_right 0 0 3 7 (-1196154629920) true = box27686_31_gram78_right := by decide +kernel

private theorem box27686_31_gram79_run : box27686_31_gram78_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram78_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram78_left

private def box27686_31_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram78_left 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram79_left : Option (Grid 12) := box27686_31_gram79_leftRows.map Grid.ofRows
private theorem box27686_31_gram79_left_eq : splitChild? row27686Orientation.signs box27686_31_gram78_left 0 0 1 10 (52835198318171) false = box27686_31_gram79_left := by decide +kernel

private def box27686_31_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram78_left 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram79_right : Option (Grid 12) := box27686_31_gram79_rightRows.map Grid.ofRows
private theorem box27686_31_gram79_right_eq : splitChild? row27686Orientation.signs box27686_31_gram78_left 0 0 1 10 (52835198318171) true = box27686_31_gram79_right := by decide +kernel

private def box27686_31_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram79_left.bind (run row27686Orientation.signs 20 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1))).map Grid.toRows)
private def box27686_31_gram80_run0 : Option (Grid 12) := box27686_31_gram80_run0Rows.map Grid.ofRows
private theorem box27686_31_gram80_run0_eq : (box27686_31_gram79_left.bind (run row27686Orientation.signs 20 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1)) = box27686_31_gram80_run0 := by decide +kernel

private theorem box27686_31_gram80_run : box27686_31_gram79_left.bind (run row27686Orientation.signs 20 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1) = box27686_31_gram80_run0 :=
  box27686_31_gram80_run0_eq

private def box27686_31_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram80_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram80_left : Option (Grid 12) := box27686_31_gram80_leftRows.map Grid.ofRows
private theorem box27686_31_gram80_left_eq : splitChild? row27686Orientation.signs box27686_31_gram80_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram80_left := by decide +kernel

private def box27686_31_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram80_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram80_right : Option (Grid 12) := box27686_31_gram80_rightRows.map Grid.ofRows
private theorem box27686_31_gram80_right_eq : splitChild? row27686Orientation.signs box27686_31_gram80_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram80_right := by decide +kernel

private def box27686_31_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram80_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_31_gram81_run0 : Option (Grid 12) := box27686_31_gram81_run0Rows.map Grid.ofRows
private theorem box27686_31_gram81_run0_eq : (box27686_31_gram80_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_31_gram81_run0 := by decide +kernel

private theorem box27686_31_gram81_run : box27686_31_gram80_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_31_gram81_run0 :=
  box27686_31_gram81_run0_eq

def box27686_31_gram81 : Tree 12 := .close 2 0x705275a1
private theorem box27686_31_gram81_checked : box27686_31_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram80_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram81_run (by decide +kernel)

private def box27686_31_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram80_right.bind (run row27686Orientation.signs 16 0x907497839810807387a187a39741a34191434371437575a1a471547170317521))).map Grid.toRows)
private def box27686_31_gram82_run0 : Option (Grid 12) := box27686_31_gram82_run0Rows.map Grid.ofRows
private theorem box27686_31_gram82_run0_eq : (box27686_31_gram80_right.bind (run row27686Orientation.signs 16 0x907497839810807387a187a39741a34191434371437575a1a471547170317521)) = box27686_31_gram82_run0 := by decide +kernel

private theorem box27686_31_gram82_run : box27686_31_gram80_right.bind (run row27686Orientation.signs 16 0x907497839810807387a187a39741a34191434371437575a1a471547170317521) = box27686_31_gram82_run0 :=
  box27686_31_gram82_run0_eq

def box27686_31_gram82 : Tree 12 := .close 16 0x907497839810807387a187a39741a34191434371437575a1a471547170317521
private theorem box27686_31_gram82_checked : box27686_31_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram80_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram82_run (by decide +kernel)

def box27686_31_gram80 : Tree 12 := .split 20 0x21a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a7a25121a754a1 1 7 (-139492846566683) box27686_31_gram81 box27686_31_gram82
private theorem box27686_31_gram80_checked : box27686_31_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram80_run box27686_31_gram80_left_eq box27686_31_gram80_right_eq box27686_31_gram81_checked box27686_31_gram82_checked

private def box27686_31_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram79_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_31_gram83_run0 : Option (Grid 12) := box27686_31_gram83_run0Rows.map Grid.ofRows
private theorem box27686_31_gram83_run0_eq : (box27686_31_gram79_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_31_gram83_run0 := by decide +kernel

private theorem box27686_31_gram83_run : box27686_31_gram79_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_31_gram83_run0 :=
  box27686_31_gram83_run0_eq

private def box27686_31_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram83_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram83_left : Option (Grid 12) := box27686_31_gram83_leftRows.map Grid.ofRows
private theorem box27686_31_gram83_left_eq : splitChild? row27686Orientation.signs box27686_31_gram83_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram83_left := by decide +kernel

private def box27686_31_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram83_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram83_right : Option (Grid 12) := box27686_31_gram83_rightRows.map Grid.ofRows
private theorem box27686_31_gram83_right_eq : splitChild? row27686Orientation.signs box27686_31_gram83_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram83_right := by decide +kernel

private def box27686_31_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram83_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a0739073a341a04143709740a47197417031))).map Grid.toRows)
private def box27686_31_gram84_run0 : Option (Grid 12) := box27686_31_gram84_run0Rows.map Grid.ofRows
private theorem box27686_31_gram84_run0_eq : (box27686_31_gram83_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a0739073a341a04143709740a47197417031)) = box27686_31_gram84_run0 := by decide +kernel

private theorem box27686_31_gram84_run : box27686_31_gram83_left.bind (run row27686Orientation.signs 15 0x987387a19870974087a380a3a0739073a341a04143709740a47197417031) = box27686_31_gram84_run0 :=
  box27686_31_gram84_run0_eq

def box27686_31_gram84 : Tree 12 := .close 15 0x987387a19870974087a380a3a0739073a341a04143709740a47197417031
private theorem box27686_31_gram84_checked : box27686_31_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram83_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram84_run (by decide +kernel)

private def box27686_31_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram83_right.bind (run row27686Orientation.signs 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031))).map Grid.toRows)
private def box27686_31_gram85_run0 : Option (Grid 12) := box27686_31_gram85_run0Rows.map Grid.ofRows
private theorem box27686_31_gram85_run0_eq : (box27686_31_gram83_right.bind (run row27686Orientation.signs 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031)) = box27686_31_gram85_run0 := by decide +kernel

private theorem box27686_31_gram85_run : box27686_31_gram83_right.bind (run row27686Orientation.signs 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031) = box27686_31_gram85_run0 :=
  box27686_31_gram85_run0_eq

def box27686_31_gram85 : Tree 12 := .close 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031
private theorem box27686_31_gram85_checked : box27686_31_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram83_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram85_run (by decide +kernel)

def box27686_31_gram83 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139492846566683) box27686_31_gram84 box27686_31_gram85
private theorem box27686_31_gram83_checked : box27686_31_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram83_run box27686_31_gram83_left_eq box27686_31_gram83_right_eq box27686_31_gram84_checked box27686_31_gram85_checked

def box27686_31_gram79 : Tree 12 := .split 0 0x0 1 10 (52835198318171) box27686_31_gram80 box27686_31_gram83
private theorem box27686_31_gram79_checked : box27686_31_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram79_run box27686_31_gram79_left_eq box27686_31_gram79_right_eq box27686_31_gram80_checked box27686_31_gram83_checked

private def box27686_31_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram78_right.bind (run row27686Orientation.signs 6 0x632032109173217332717031))).map Grid.toRows)
private def box27686_31_gram86_run0 : Option (Grid 12) := box27686_31_gram86_run0Rows.map Grid.ofRows
private theorem box27686_31_gram86_run0_eq : (box27686_31_gram78_right.bind (run row27686Orientation.signs 6 0x632032109173217332717031)) = box27686_31_gram86_run0 := by decide +kernel

private theorem box27686_31_gram86_run : box27686_31_gram78_right.bind (run row27686Orientation.signs 6 0x632032109173217332717031) = box27686_31_gram86_run0 :=
  box27686_31_gram86_run0_eq

private def box27686_31_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram86_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram86_left : Option (Grid 12) := box27686_31_gram86_leftRows.map Grid.ofRows
private theorem box27686_31_gram86_left_eq : splitChild? row27686Orientation.signs box27686_31_gram86_run0 0 0 1 10 (52835198318171) false = box27686_31_gram86_left := by decide +kernel

private def box27686_31_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram86_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram86_right : Option (Grid 12) := box27686_31_gram86_rightRows.map Grid.ofRows
private theorem box27686_31_gram86_right_eq : splitChild? row27686Orientation.signs box27686_31_gram86_run0 0 0 1 10 (52835198318171) true = box27686_31_gram86_right := by decide +kernel

private def box27686_31_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram86_left.bind (run row27686Orientation.signs 32 0x87a3a341a471437171a575636370703171a575637653637043757653607275a154717031637071a563757563765363706320321021a760726375765375a154a1))).map Grid.toRows)
private def box27686_31_gram87_run0 : Option (Grid 12) := box27686_31_gram87_run0Rows.map Grid.ofRows
private theorem box27686_31_gram87_run0_eq : (box27686_31_gram86_left.bind (run row27686Orientation.signs 32 0x87a3a341a471437171a575636370703171a575637653637043757653607275a154717031637071a563757563765363706320321021a760726375765375a154a1)) = box27686_31_gram87_run0 := by decide +kernel

private theorem box27686_31_gram87_run : box27686_31_gram86_left.bind (run row27686Orientation.signs 32 0x87a3a341a471437171a575636370703171a575637653637043757653607275a154717031637071a563757563765363706320321021a760726375765375a154a1) = box27686_31_gram87_run0 :=
  box27686_31_gram87_run0_eq

private def box27686_31_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram87_run0 0 0 1 7 (-133061685989611) false).map Grid.toRows)
private def box27686_31_gram87_left : Option (Grid 12) := box27686_31_gram87_leftRows.map Grid.ofRows
private theorem box27686_31_gram87_left_eq : splitChild? row27686Orientation.signs box27686_31_gram87_run0 0 0 1 7 (-133061685989611) false = box27686_31_gram87_left := by decide +kernel

private def box27686_31_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram87_run0 0 0 1 7 (-133061685989611) true).map Grid.toRows)
private def box27686_31_gram87_right : Option (Grid 12) := box27686_31_gram87_rightRows.map Grid.ofRows
private theorem box27686_31_gram87_right_eq : splitChild? row27686Orientation.signs box27686_31_gram87_run0 0 0 1 7 (-133061685989611) true = box27686_31_gram87_right := by decide +kernel

private def box27686_31_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram87_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_31_gram88_run0 : Option (Grid 12) := box27686_31_gram88_run0Rows.map Grid.ofRows
private theorem box27686_31_gram88_run0_eq : (box27686_31_gram87_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_31_gram88_run0 := by decide +kernel

private theorem box27686_31_gram88_run : box27686_31_gram87_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_31_gram88_run0 :=
  box27686_31_gram88_run0_eq

def box27686_31_gram88 : Tree 12 := .close 2 0x705275a1
private theorem box27686_31_gram88_checked : box27686_31_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram88_run (by decide +kernel)

private def box27686_31_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram87_right.bind (run row27686Orientation.signs 9 0x87418490981084a784938073914387a14371))).map Grid.toRows)
private def box27686_31_gram89_run0 : Option (Grid 12) := box27686_31_gram89_run0Rows.map Grid.ofRows
private theorem box27686_31_gram89_run0_eq : (box27686_31_gram87_right.bind (run row27686Orientation.signs 9 0x87418490981084a784938073914387a14371)) = box27686_31_gram89_run0 := by decide +kernel

private theorem box27686_31_gram89_run : box27686_31_gram87_right.bind (run row27686Orientation.signs 9 0x87418490981084a784938073914387a14371) = box27686_31_gram89_run0 :=
  box27686_31_gram89_run0_eq

def box27686_31_gram89 : Tree 12 := .close 9 0x87418490981084a784938073914387a14371
private theorem box27686_31_gram89_checked : box27686_31_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram89_run (by decide +kernel)

def box27686_31_gram87 : Tree 12 := .split 32 0x87a3a341a471437171a575636370703171a575637653637043757653607275a154717031637071a563757563765363706320321021a760726375765375a154a1 1 7 (-133061685989611) box27686_31_gram88 box27686_31_gram89
private theorem box27686_31_gram87_checked : box27686_31_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram86_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram87_run box27686_31_gram87_left_eq box27686_31_gram87_right_eq box27686_31_gram88_checked box27686_31_gram89_checked

private theorem box27686_31_gram90_run : box27686_31_gram86_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram86_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram86_right

private def box27686_31_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram86_right 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram90_left : Option (Grid 12) := box27686_31_gram90_leftRows.map Grid.ofRows
private theorem box27686_31_gram90_left_eq : splitChild? row27686Orientation.signs box27686_31_gram86_right 0 0 1 7 (-139492846566683) false = box27686_31_gram90_left := by decide +kernel

private def box27686_31_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram86_right 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram90_right : Option (Grid 12) := box27686_31_gram90_rightRows.map Grid.ofRows
private theorem box27686_31_gram90_right_eq : splitChild? row27686Orientation.signs box27686_31_gram86_right 0 0 1 7 (-139492846566683) true = box27686_31_gram90_right := by decide +kernel

private def box27686_31_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram90_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414370a471437197417031))).map Grid.toRows)
private def box27686_31_gram91_run0 : Option (Grid 12) := box27686_31_gram91_run0Rows.map Grid.ofRows
private theorem box27686_31_gram91_run0_eq : (box27686_31_gram90_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414370a471437197417031)) = box27686_31_gram91_run0 := by decide +kernel

private theorem box27686_31_gram91_run : box27686_31_gram90_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414370a471437197417031) = box27686_31_gram91_run0 :=
  box27686_31_gram91_run0_eq

def box27686_31_gram91 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414370a471437197417031
private theorem box27686_31_gram91_checked : box27686_31_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram91_run (by decide +kernel)

private def box27686_31_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram90_right.bind (run row27686Orientation.signs 20 0x80948493807387a184a198718471974084a787a3a3414031917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_31_gram92_run0 : Option (Grid 12) := box27686_31_gram92_run0Rows.map Grid.ofRows
private theorem box27686_31_gram92_run0_eq : (box27686_31_gram90_right.bind (run row27686Orientation.signs 20 0x80948493807387a184a198718471974084a787a3a3414031917343714351974054a1a47197417031)) = box27686_31_gram92_run0 := by decide +kernel

private theorem box27686_31_gram92_run : box27686_31_gram90_right.bind (run row27686Orientation.signs 20 0x80948493807387a184a198718471974084a787a3a3414031917343714351974054a1a47197417031) = box27686_31_gram92_run0 :=
  box27686_31_gram92_run0_eq

def box27686_31_gram92 : Tree 12 := .close 20 0x80948493807387a184a198718471974084a787a3a3414031917343714351974054a1a47197417031
private theorem box27686_31_gram92_checked : box27686_31_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram90_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram92_run (by decide +kernel)

def box27686_31_gram90 : Tree 12 := .split 0 0x0 1 7 (-139492846566683) box27686_31_gram91 box27686_31_gram92
private theorem box27686_31_gram90_checked : box27686_31_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram90_run box27686_31_gram90_left_eq box27686_31_gram90_right_eq box27686_31_gram91_checked box27686_31_gram92_checked

def box27686_31_gram86 : Tree 12 := .split 6 0x632032109173217332717031 1 10 (52835198318171) box27686_31_gram87 box27686_31_gram90
private theorem box27686_31_gram86_checked : box27686_31_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram86_run box27686_31_gram86_left_eq box27686_31_gram86_right_eq box27686_31_gram87_checked box27686_31_gram90_checked

def box27686_31_gram78 : Tree 12 := .split 0 0x0 3 7 (-1196154629920) box27686_31_gram79 box27686_31_gram86
private theorem box27686_31_gram78_checked : box27686_31_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram78_run box27686_31_gram78_left_eq box27686_31_gram78_right_eq box27686_31_gram79_checked box27686_31_gram86_checked

def box27686_31_gram76 : Tree 12 := .split 0 0x0 1 7 (-158923212244651) box27686_31_gram77 box27686_31_gram78
private theorem box27686_31_gram76_checked : box27686_31_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram75_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram76_run box27686_31_gram76_left_eq box27686_31_gram76_right_eq box27686_31_gram77_checked box27686_31_gram78_checked

private theorem box27686_31_gram93_run : box27686_31_gram75_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram75_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram75_right

private def box27686_31_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram75_right 0 0 1 7 (-158923212244651) false).map Grid.toRows)
private def box27686_31_gram93_left : Option (Grid 12) := box27686_31_gram93_leftRows.map Grid.ofRows
private theorem box27686_31_gram93_left_eq : splitChild? row27686Orientation.signs box27686_31_gram75_right 0 0 1 7 (-158923212244651) false = box27686_31_gram93_left := by decide +kernel

private def box27686_31_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram75_right 0 0 1 7 (-158923212244651) true).map Grid.toRows)
private def box27686_31_gram93_right : Option (Grid 12) := box27686_31_gram93_rightRows.map Grid.ofRows
private theorem box27686_31_gram93_right_eq : splitChild? row27686Orientation.signs box27686_31_gram75_right 0 0 1 7 (-158923212244651) true = box27686_31_gram93_right := by decide +kernel

private def box27686_31_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram93_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_31_gram94_run0 : Option (Grid 12) := box27686_31_gram94_run0Rows.map Grid.ofRows
private theorem box27686_31_gram94_run0_eq : (box27686_31_gram93_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_31_gram94_run0 := by decide +kernel

private theorem box27686_31_gram94_run : box27686_31_gram93_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_31_gram94_run0 :=
  box27686_31_gram94_run0_eq

def box27686_31_gram94 : Tree 12 := .close 2 0x31203271
private theorem box27686_31_gram94_checked : box27686_31_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram94_run (by decide +kernel)

private def box27686_31_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram93_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_31_gram95_run0 : Option (Grid 12) := box27686_31_gram95_run0Rows.map Grid.ofRows
private theorem box27686_31_gram95_run0_eq : (box27686_31_gram93_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram95_run0 := by decide +kernel

private theorem box27686_31_gram95_run : box27686_31_gram93_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram95_run0 :=
  box27686_31_gram95_run0_eq

private def box27686_31_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram95_run0 0 0 3 7 (-1196154629920) false).map Grid.toRows)
private def box27686_31_gram95_left : Option (Grid 12) := box27686_31_gram95_leftRows.map Grid.ofRows
private theorem box27686_31_gram95_left_eq : splitChild? row27686Orientation.signs box27686_31_gram95_run0 0 0 3 7 (-1196154629920) false = box27686_31_gram95_left := by decide +kernel

private def box27686_31_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram95_run0 0 0 3 7 (-1196154629920) true).map Grid.toRows)
private def box27686_31_gram95_right : Option (Grid 12) := box27686_31_gram95_rightRows.map Grid.ofRows
private theorem box27686_31_gram95_right_eq : splitChild? row27686Orientation.signs box27686_31_gram95_run0 0 0 3 7 (-1196154629920) true = box27686_31_gram95_right := by decide +kernel

private theorem box27686_31_gram96_run : box27686_31_gram95_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram95_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram95_left

private def box27686_31_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram95_left 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram96_left : Option (Grid 12) := box27686_31_gram96_leftRows.map Grid.ofRows
private theorem box27686_31_gram96_left_eq : splitChild? row27686Orientation.signs box27686_31_gram95_left 0 0 1 10 (97653386698533) false = box27686_31_gram96_left := by decide +kernel

private def box27686_31_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram95_left 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram96_right : Option (Grid 12) := box27686_31_gram96_rightRows.map Grid.ofRows
private theorem box27686_31_gram96_right_eq : splitChild? row27686Orientation.signs box27686_31_gram95_left 0 0 1 10 (97653386698533) true = box27686_31_gram96_right := by decide +kernel

private def box27686_31_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram96_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_31_gram97_run0 : Option (Grid 12) := box27686_31_gram97_run0Rows.map Grid.ofRows
private theorem box27686_31_gram97_run0_eq : (box27686_31_gram96_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_31_gram97_run0 := by decide +kernel

private theorem box27686_31_gram97_run : box27686_31_gram96_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_31_gram97_run0 :=
  box27686_31_gram97_run0_eq

private def box27686_31_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram97_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram97_left : Option (Grid 12) := box27686_31_gram97_leftRows.map Grid.ofRows
private theorem box27686_31_gram97_left_eq : splitChild? row27686Orientation.signs box27686_31_gram97_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram97_left := by decide +kernel

private def box27686_31_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram97_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram97_right : Option (Grid 12) := box27686_31_gram97_rightRows.map Grid.ofRows
private theorem box27686_31_gram97_right_eq : splitChild? row27686Orientation.signs box27686_31_gram97_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram97_right := by decide +kernel

private def box27686_31_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram97_left.bind (run row27686Orientation.signs 25 0xa194a983917398a097a073a8a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_31_gram98_run0 : Option (Grid 12) := box27686_31_gram98_run0Rows.map Grid.ofRows
private theorem box27686_31_gram98_run0_eq : (box27686_31_gram97_left.bind (run row27686Orientation.signs 25 0xa194a983917398a097a073a8a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031)) = box27686_31_gram98_run0 := by decide +kernel

private theorem box27686_31_gram98_run : box27686_31_gram97_left.bind (run row27686Orientation.signs 25 0xa194a983917398a097a073a8a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031) = box27686_31_gram98_run0 :=
  box27686_31_gram98_run0_eq

def box27686_31_gram98 : Tree 12 := .close 25 0xa194a983917398a097a073a8a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031
private theorem box27686_31_gram98_checked : box27686_31_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram97_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram98_run (by decide +kernel)

private def box27686_31_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram97_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031))).map Grid.toRows)
private def box27686_31_gram99_run0 : Option (Grid 12) := box27686_31_gram99_run0Rows.map Grid.ofRows
private theorem box27686_31_gram99_run0_eq : (box27686_31_gram97_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031)) = box27686_31_gram99_run0 := by decide +kernel

private theorem box27686_31_gram99_run : box27686_31_gram97_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031) = box27686_31_gram99_run0 :=
  box27686_31_gram99_run0_eq

private def box27686_31_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram99_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram99_left : Option (Grid 12) := box27686_31_gram99_leftRows.map Grid.ofRows
private theorem box27686_31_gram99_left_eq : splitChild? row27686Orientation.signs box27686_31_gram99_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram99_left := by decide +kernel

private def box27686_31_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram99_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram99_right : Option (Grid 12) := box27686_31_gram99_rightRows.map Grid.ofRows
private theorem box27686_31_gram99_right_eq : splitChild? row27686Orientation.signs box27686_31_gram99_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram99_right := by decide +kernel

private def box27686_31_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram99_left.bind (run row27686Orientation.signs 12 0x9174978387a1918098108173807387a1809187a391737031))).map Grid.toRows)
private def box27686_31_gram100_run0 : Option (Grid 12) := box27686_31_gram100_run0Rows.map Grid.ofRows
private theorem box27686_31_gram100_run0_eq : (box27686_31_gram99_left.bind (run row27686Orientation.signs 12 0x9174978387a1918098108173807387a1809187a391737031)) = box27686_31_gram100_run0 := by decide +kernel

private theorem box27686_31_gram100_run : box27686_31_gram99_left.bind (run row27686Orientation.signs 12 0x9174978387a1918098108173807387a1809187a391737031) = box27686_31_gram100_run0 :=
  box27686_31_gram100_run0_eq

def box27686_31_gram100 : Tree 12 := .close 12 0x9174978387a1918098108173807387a1809187a391737031
private theorem box27686_31_gram100_checked : box27686_31_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram100_run (by decide +kernel)

private def box27686_31_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram99_right.bind (run row27686Orientation.signs 17 0x987387a1974181909180981091749783807387a19870974087a390738073a3717031))).map Grid.toRows)
private def box27686_31_gram101_run0 : Option (Grid 12) := box27686_31_gram101_run0Rows.map Grid.ofRows
private theorem box27686_31_gram101_run0_eq : (box27686_31_gram99_right.bind (run row27686Orientation.signs 17 0x987387a1974181909180981091749783807387a19870974087a390738073a3717031)) = box27686_31_gram101_run0 := by decide +kernel

private theorem box27686_31_gram101_run : box27686_31_gram99_right.bind (run row27686Orientation.signs 17 0x987387a1974181909180981091749783807387a19870974087a390738073a3717031) = box27686_31_gram101_run0 :=
  box27686_31_gram101_run0_eq

def box27686_31_gram101 : Tree 12 := .close 17 0x987387a1974181909180981091749783807387a19870974087a390738073a3717031
private theorem box27686_31_gram101_checked : box27686_31_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram101_run (by decide +kernel)

def box27686_31_gram99 : Tree 12 := .split 9 0x974087a39741a34140319143a47143717031 3 7 (-12912544200996) box27686_31_gram100 box27686_31_gram101
private theorem box27686_31_gram99_checked : box27686_31_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram99_run box27686_31_gram99_left_eq box27686_31_gram99_right_eq box27686_31_gram100_checked box27686_31_gram101_checked

def box27686_31_gram97 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-139492846566683) box27686_31_gram98 box27686_31_gram99
private theorem box27686_31_gram97_checked : box27686_31_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram96_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram97_run box27686_31_gram97_left_eq box27686_31_gram97_right_eq box27686_31_gram98_checked box27686_31_gram99_checked

private def box27686_31_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram96_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_31_gram102_run0 : Option (Grid 12) := box27686_31_gram102_run0Rows.map Grid.ofRows
private theorem box27686_31_gram102_run0_eq : (box27686_31_gram96_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_31_gram102_run0 := by decide +kernel

private theorem box27686_31_gram102_run : box27686_31_gram96_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_31_gram102_run0 :=
  box27686_31_gram102_run0_eq

private def box27686_31_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram102_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram102_left : Option (Grid 12) := box27686_31_gram102_leftRows.map Grid.ofRows
private theorem box27686_31_gram102_left_eq : splitChild? row27686Orientation.signs box27686_31_gram102_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram102_left := by decide +kernel

private def box27686_31_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram102_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram102_right : Option (Grid 12) := box27686_31_gram102_rightRows.map Grid.ofRows
private theorem box27686_31_gram102_right_eq : splitChild? row27686Orientation.signs box27686_31_gram102_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram102_right := by decide +kernel

private def box27686_31_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram102_left.bind (run row27686Orientation.signs 10 0x87a3a051a34150419740a4715471437197417031))).map Grid.toRows)
private def box27686_31_gram103_run0 : Option (Grid 12) := box27686_31_gram103_run0Rows.map Grid.ofRows
private theorem box27686_31_gram103_run0_eq : (box27686_31_gram102_left.bind (run row27686Orientation.signs 10 0x87a3a051a34150419740a4715471437197417031)) = box27686_31_gram103_run0 := by decide +kernel

private theorem box27686_31_gram103_run : box27686_31_gram102_left.bind (run row27686Orientation.signs 10 0x87a3a051a34150419740a4715471437197417031) = box27686_31_gram103_run0 :=
  box27686_31_gram103_run0_eq

private def box27686_31_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram103_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram103_left : Option (Grid 12) := box27686_31_gram103_leftRows.map Grid.ofRows
private theorem box27686_31_gram103_left_eq : splitChild? row27686Orientation.signs box27686_31_gram103_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram103_left := by decide +kernel

private def box27686_31_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram103_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram103_right : Option (Grid 12) := box27686_31_gram103_rightRows.map Grid.ofRows
private theorem box27686_31_gram103_right_eq : splitChild? row27686Orientation.signs box27686_31_gram103_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram103_right := by decide +kernel

private def box27686_31_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram103_left.bind (run row27686Orientation.signs 12 0x98708091987091738073a0414031974087a3907343717031))).map Grid.toRows)
private def box27686_31_gram104_run0 : Option (Grid 12) := box27686_31_gram104_run0Rows.map Grid.ofRows
private theorem box27686_31_gram104_run0_eq : (box27686_31_gram103_left.bind (run row27686Orientation.signs 12 0x98708091987091738073a0414031974087a3907343717031)) = box27686_31_gram104_run0 := by decide +kernel

private theorem box27686_31_gram104_run : box27686_31_gram103_left.bind (run row27686Orientation.signs 12 0x98708091987091738073a0414031974087a3907343717031) = box27686_31_gram104_run0 :=
  box27686_31_gram104_run0_eq

private def box27686_31_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram104_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram104_left : Option (Grid 12) := box27686_31_gram104_leftRows.map Grid.ofRows
private theorem box27686_31_gram104_left_eq : splitChild? row27686Orientation.signs box27686_31_gram104_run0 0 0 1 10 (108857933793623) false = box27686_31_gram104_left := by decide +kernel

private def box27686_31_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram104_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram104_right : Option (Grid 12) := box27686_31_gram104_rightRows.map Grid.ofRows
private theorem box27686_31_gram104_right_eq : splitChild? row27686Orientation.signs box27686_31_gram104_run0 0 0 1 10 (108857933793623) true = box27686_31_gram104_right := by decide +kernel

private def box27686_31_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram104_left.bind (run row27686Orientation.signs 11 0xa983a341a4909870a940a09487a3a983a083a471a341))).map Grid.toRows)
private def box27686_31_gram105_run0 : Option (Grid 12) := box27686_31_gram105_run0Rows.map Grid.ofRows
private theorem box27686_31_gram105_run0_eq : (box27686_31_gram104_left.bind (run row27686Orientation.signs 11 0xa983a341a4909870a940a09487a3a983a083a471a341)) = box27686_31_gram105_run0 := by decide +kernel

private theorem box27686_31_gram105_run : box27686_31_gram104_left.bind (run row27686Orientation.signs 11 0xa983a341a4909870a940a09487a3a983a083a471a341) = box27686_31_gram105_run0 :=
  box27686_31_gram105_run0_eq

def box27686_31_gram105 : Tree 12 := .close 11 0xa983a341a4909870a940a09487a3a983a083a471a341
private theorem box27686_31_gram105_checked : box27686_31_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram104_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram105_run (by decide +kernel)

private def box27686_31_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram104_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490987087a380a3a983a471a051a341a041))).map Grid.toRows)
private def box27686_31_gram106_run0 : Option (Grid 12) := box27686_31_gram106_run0Rows.map Grid.ofRows
private theorem box27686_31_gram106_run0_eq : (box27686_31_gram104_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490987087a380a3a983a471a051a341a041)) = box27686_31_gram106_run0 := by decide +kernel

private theorem box27686_31_gram106_run : box27686_31_gram104_right.bind (run row27686Orientation.signs 13 0xa094a983a341a041a490987087a380a3a983a471a051a341a041) = box27686_31_gram106_run0 :=
  box27686_31_gram106_run0_eq

def box27686_31_gram106 : Tree 12 := .close 13 0xa094a983a341a041a490987087a380a3a983a471a051a341a041
private theorem box27686_31_gram106_checked : box27686_31_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram104_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram106_run (by decide +kernel)

def box27686_31_gram104 : Tree 12 := .split 12 0x98708091987091738073a0414031974087a3907343717031 1 10 (108857933793623) box27686_31_gram105 box27686_31_gram106
private theorem box27686_31_gram104_checked : box27686_31_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram104_run box27686_31_gram104_left_eq box27686_31_gram104_right_eq box27686_31_gram105_checked box27686_31_gram106_checked

private def box27686_31_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram103_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490987073a887a38793a9838073a341a49098708793a98380739870a9408793907380739870974087a3879390738073a341a04140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_31_gram107_run0 : Option (Grid 12) := box27686_31_gram107_run0Rows.map Grid.ofRows
private theorem box27686_31_gram107_run0_eq : (box27686_31_gram103_right.bind (run row27686Orientation.signs 32 0x73a88793a341a490987073a887a38793a9838073a341a49098708793a98380739870a9408793907380739870974087a3879390738073a341a04140319870974087a39073807343717031)) = box27686_31_gram107_run0 := by decide +kernel

private def box27686_31_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram107_run0.bind (run row27686Orientation.signs 5 0x73a88793a341a4909870))).map Grid.toRows)
private def box27686_31_gram107_run32 : Option (Grid 12) := box27686_31_gram107_run32Rows.map Grid.ofRows
private theorem box27686_31_gram107_run32_eq : (box27686_31_gram107_run0.bind (run row27686Orientation.signs 5 0x73a88793a341a4909870)) = box27686_31_gram107_run32 := by decide +kernel

private theorem box27686_31_gram107_run : box27686_31_gram103_right.bind (run row27686Orientation.signs 37 0x73a88793a341a490987073a887a38793a9838073a341a49098708793a98380739870a9408793907380739870974087a3879390738073a341a04140319870974087a39073807343717031) = box27686_31_gram107_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x73a88793a341a490987073a887a38793a9838073a341a49098708793a98380739870a9408793907380739870974087a3879390738073a341a04140319870974087a39073807343717031 box27686_31_gram107_run0_eq (box27686_31_gram107_run32_eq)

def box27686_31_gram107 : Tree 12 := .close 37 0x73a88793a341a490987073a887a38793a9838073a341a49098708793a98380739870a9408793907380739870974087a3879390738073a341a04140319870974087a39073807343717031
private theorem box27686_31_gram107_checked : box27686_31_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram103_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram107_run (by decide +kernel)

def box27686_31_gram103 : Tree 12 := .split 10 0x87a3a051a34150419740a4715471437197417031 3 7 (-12912544200996) box27686_31_gram104 box27686_31_gram107
private theorem box27686_31_gram103_checked : box27686_31_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram103_run box27686_31_gram103_left_eq box27686_31_gram103_right_eq box27686_31_gram104_checked box27686_31_gram107_checked

private def box27686_31_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram102_right.bind (run row27686Orientation.signs 6 0x97314031914375a1a4714371))).map Grid.toRows)
private def box27686_31_gram108_run0 : Option (Grid 12) := box27686_31_gram108_run0Rows.map Grid.ofRows
private theorem box27686_31_gram108_run0_eq : (box27686_31_gram102_right.bind (run row27686Orientation.signs 6 0x97314031914375a1a4714371)) = box27686_31_gram108_run0 := by decide +kernel

private theorem box27686_31_gram108_run : box27686_31_gram102_right.bind (run row27686Orientation.signs 6 0x97314031914375a1a4714371) = box27686_31_gram108_run0 :=
  box27686_31_gram108_run0_eq

private def box27686_31_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram108_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram108_left : Option (Grid 12) := box27686_31_gram108_leftRows.map Grid.ofRows
private theorem box27686_31_gram108_left_eq : splitChild? row27686Orientation.signs box27686_31_gram108_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram108_left := by decide +kernel

private def box27686_31_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram108_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram108_right : Option (Grid 12) := box27686_31_gram108_rightRows.map Grid.ofRows
private theorem box27686_31_gram108_right_eq : splitChild? row27686Orientation.signs box27686_31_gram108_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram108_right := by decide +kernel

private def box27686_31_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram108_left.bind (run row27686Orientation.signs 6 0x917390739740a07343717031))).map Grid.toRows)
private def box27686_31_gram109_run0 : Option (Grid 12) := box27686_31_gram109_run0Rows.map Grid.ofRows
private theorem box27686_31_gram109_run0_eq : (box27686_31_gram108_left.bind (run row27686Orientation.signs 6 0x917390739740a07343717031)) = box27686_31_gram109_run0 := by decide +kernel

private theorem box27686_31_gram109_run : box27686_31_gram108_left.bind (run row27686Orientation.signs 6 0x917390739740a07343717031) = box27686_31_gram109_run0 :=
  box27686_31_gram109_run0_eq

private def box27686_31_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram109_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram109_left : Option (Grid 12) := box27686_31_gram109_leftRows.map Grid.ofRows
private theorem box27686_31_gram109_left_eq : splitChild? row27686Orientation.signs box27686_31_gram109_run0 0 0 1 10 (108857933793623) false = box27686_31_gram109_left := by decide +kernel

private def box27686_31_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram109_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram109_right : Option (Grid 12) := box27686_31_gram109_rightRows.map Grid.ofRows
private theorem box27686_31_gram109_right_eq : splitChild? row27686Orientation.signs box27686_31_gram109_run0 0 0 1 10 (108857933793623) true = box27686_31_gram109_right := by decide +kernel

private def box27686_31_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram109_left.bind (run row27686Orientation.signs 15 0x80a4a0948493a9839873807387a18091a341987087a380a3a471a341a041))).map Grid.toRows)
private def box27686_31_gram110_run0 : Option (Grid 12) := box27686_31_gram110_run0Rows.map Grid.ofRows
private theorem box27686_31_gram110_run0_eq : (box27686_31_gram109_left.bind (run row27686Orientation.signs 15 0x80a4a0948493a9839873807387a18091a341987087a380a3a471a341a041)) = box27686_31_gram110_run0 := by decide +kernel

private theorem box27686_31_gram110_run : box27686_31_gram109_left.bind (run row27686Orientation.signs 15 0x80a4a0948493a9839873807387a18091a341987087a380a3a471a341a041) = box27686_31_gram110_run0 :=
  box27686_31_gram110_run0_eq

def box27686_31_gram110 : Tree 12 := .close 15 0x80a4a0948493a9839873807387a18091a341987087a380a3a471a341a041
private theorem box27686_31_gram110_checked : box27686_31_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram110_run (by decide +kernel)

private def box27686_31_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram109_right.bind (run row27686Orientation.signs 8 0x73a8879398739810807387a3a341a471))).map Grid.toRows)
private def box27686_31_gram111_run0 : Option (Grid 12) := box27686_31_gram111_run0Rows.map Grid.ofRows
private theorem box27686_31_gram111_run0_eq : (box27686_31_gram109_right.bind (run row27686Orientation.signs 8 0x73a8879398739810807387a3a341a471)) = box27686_31_gram111_run0 := by decide +kernel

private theorem box27686_31_gram111_run : box27686_31_gram109_right.bind (run row27686Orientation.signs 8 0x73a8879398739810807387a3a341a471) = box27686_31_gram111_run0 :=
  box27686_31_gram111_run0_eq

def box27686_31_gram111 : Tree 12 := .close 8 0x73a8879398739810807387a3a341a471
private theorem box27686_31_gram111_checked : box27686_31_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram111_run (by decide +kernel)

def box27686_31_gram109 : Tree 12 := .split 6 0x917390739740a07343717031 1 10 (108857933793623) box27686_31_gram110 box27686_31_gram111
private theorem box27686_31_gram109_checked : box27686_31_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram108_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram109_run box27686_31_gram109_left_eq box27686_31_gram109_right_eq box27686_31_gram110_checked box27686_31_gram111_checked

private def box27686_31_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram108_right.bind (run row27686Orientation.signs 4 0x9073974050737031))).map Grid.toRows)
private def box27686_31_gram112_run0 : Option (Grid 12) := box27686_31_gram112_run0Rows.map Grid.ofRows
private theorem box27686_31_gram112_run0_eq : (box27686_31_gram108_right.bind (run row27686Orientation.signs 4 0x9073974050737031)) = box27686_31_gram112_run0 := by decide +kernel

private theorem box27686_31_gram112_run : box27686_31_gram108_right.bind (run row27686Orientation.signs 4 0x9073974050737031) = box27686_31_gram112_run0 :=
  box27686_31_gram112_run0_eq

private def box27686_31_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram112_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram112_left : Option (Grid 12) := box27686_31_gram112_leftRows.map Grid.ofRows
private theorem box27686_31_gram112_left_eq : splitChild? row27686Orientation.signs box27686_31_gram112_run0 0 0 1 10 (108857933793623) false = box27686_31_gram112_left := by decide +kernel

private def box27686_31_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram112_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram112_right : Option (Grid 12) := box27686_31_gram112_rightRows.map Grid.ofRows
private theorem box27686_31_gram112_right_eq : splitChild? row27686Orientation.signs box27686_31_gram112_run0 0 0 1 10 (108857933793623) true = box27686_31_gram112_right := by decide +kernel

private def box27686_31_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram112_left.bind (run row27686Orientation.signs 17 0xa087a09470948793a98397839873807387a1987087a380a3a073a471a371a341a041))).map Grid.toRows)
private def box27686_31_gram113_run0 : Option (Grid 12) := box27686_31_gram113_run0Rows.map Grid.ofRows
private theorem box27686_31_gram113_run0_eq : (box27686_31_gram112_left.bind (run row27686Orientation.signs 17 0xa087a09470948793a98397839873807387a1987087a380a3a073a471a371a341a041)) = box27686_31_gram113_run0 := by decide +kernel

private theorem box27686_31_gram113_run : box27686_31_gram112_left.bind (run row27686Orientation.signs 17 0xa087a09470948793a98397839873807387a1987087a380a3a073a471a371a341a041) = box27686_31_gram113_run0 :=
  box27686_31_gram113_run0_eq

def box27686_31_gram113 : Tree 12 := .close 17 0xa087a09470948793a98397839873807387a1987087a380a3a073a471a371a341a041
private theorem box27686_31_gram113_checked : box27686_31_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram112_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram113_run (by decide +kernel)

private def box27686_31_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram112_right.bind (run row27686Orientation.signs 32 0xa094a08490a3a9838073a34187a084a0a49080a790a4a09487938493a9839873a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051))).map Grid.toRows)
private def box27686_31_gram114_run0 : Option (Grid 12) := box27686_31_gram114_run0Rows.map Grid.ofRows
private theorem box27686_31_gram114_run0_eq : (box27686_31_gram112_right.bind (run row27686Orientation.signs 32 0xa094a08490a3a9838073a34187a084a0a49080a790a4a09487938493a9839873a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051)) = box27686_31_gram114_run0 := by decide +kernel

private def box27686_31_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram114_run0.bind (run row27686Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27686_31_gram114_run32 : Option (Grid 12) := box27686_31_gram114_run32Rows.map Grid.ofRows
private theorem box27686_31_gram114_run32_eq : (box27686_31_gram114_run0.bind (run row27686Orientation.signs 1 0xa094)) = box27686_31_gram114_run32 := by decide +kernel

private theorem box27686_31_gram114_run : box27686_31_gram112_right.bind (run row27686Orientation.signs 33 0xa094a08490a3a9838073a34187a084a0a49080a790a4a09487938493a9839873a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051) = box27686_31_gram114_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa094a08490a3a9838073a34187a084a0a49080a790a4a09487938493a9839873a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051 box27686_31_gram114_run0_eq (box27686_31_gram114_run32_eq)

def box27686_31_gram114 : Tree 12 := .close 33 0xa094a08490a3a9838073a34187a084a0a49080a790a4a09487938493a9839873a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051
private theorem box27686_31_gram114_checked : box27686_31_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram112_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram114_run (by decide +kernel)

def box27686_31_gram112 : Tree 12 := .split 4 0x9073974050737031 1 10 (108857933793623) box27686_31_gram113 box27686_31_gram114
private theorem box27686_31_gram112_checked : box27686_31_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram108_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram112_run box27686_31_gram112_left_eq box27686_31_gram112_right_eq box27686_31_gram113_checked box27686_31_gram114_checked

def box27686_31_gram108 : Tree 12 := .split 6 0x97314031914375a1a4714371 3 7 (-12912544200996) box27686_31_gram109 box27686_31_gram112
private theorem box27686_31_gram108_checked : box27686_31_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram102_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram108_run box27686_31_gram108_left_eq box27686_31_gram108_right_eq box27686_31_gram109_checked box27686_31_gram112_checked

def box27686_31_gram102 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139492846566683) box27686_31_gram103 box27686_31_gram108
private theorem box27686_31_gram102_checked : box27686_31_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram96_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram102_run box27686_31_gram102_left_eq box27686_31_gram102_right_eq box27686_31_gram103_checked box27686_31_gram108_checked

def box27686_31_gram96 : Tree 12 := .split 0 0x0 1 10 (97653386698533) box27686_31_gram97 box27686_31_gram102
private theorem box27686_31_gram96_checked : box27686_31_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram95_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram96_run box27686_31_gram96_left_eq box27686_31_gram96_right_eq box27686_31_gram97_checked box27686_31_gram102_checked

private def box27686_31_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram95_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_31_gram115_run0 : Option (Grid 12) := box27686_31_gram115_run0Rows.map Grid.ofRows
private theorem box27686_31_gram115_run0_eq : (box27686_31_gram95_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_31_gram115_run0 := by decide +kernel

private theorem box27686_31_gram115_run : box27686_31_gram95_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_31_gram115_run0 :=
  box27686_31_gram115_run0_eq

private def box27686_31_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram115_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram115_left : Option (Grid 12) := box27686_31_gram115_leftRows.map Grid.ofRows
private theorem box27686_31_gram115_left_eq : splitChild? row27686Orientation.signs box27686_31_gram115_run0 0 0 1 10 (97653386698533) false = box27686_31_gram115_left := by decide +kernel

private def box27686_31_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram115_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram115_right : Option (Grid 12) := box27686_31_gram115_rightRows.map Grid.ofRows
private theorem box27686_31_gram115_right_eq : splitChild? row27686Orientation.signs box27686_31_gram115_run0 0 0 1 10 (97653386698533) true = box27686_31_gram115_right := by decide +kernel

private def box27686_31_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram115_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_31_gram116_run0 : Option (Grid 12) := box27686_31_gram116_run0Rows.map Grid.ofRows
private theorem box27686_31_gram116_run0_eq : (box27686_31_gram115_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_31_gram116_run0 := by decide +kernel

private theorem box27686_31_gram116_run : box27686_31_gram115_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_31_gram116_run0 :=
  box27686_31_gram116_run0_eq

private def box27686_31_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram116_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram116_left : Option (Grid 12) := box27686_31_gram116_leftRows.map Grid.ofRows
private theorem box27686_31_gram116_left_eq : splitChild? row27686Orientation.signs box27686_31_gram116_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram116_left := by decide +kernel

private def box27686_31_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram116_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram116_right : Option (Grid 12) := box27686_31_gram116_rightRows.map Grid.ofRows
private theorem box27686_31_gram116_right_eq : splitChild? row27686Orientation.signs box27686_31_gram116_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram116_right := by decide +kernel

private def box27686_31_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram116_left.bind (run row27686Orientation.signs 18 0xa094a98398739870974087a380a3a341403190734371a04143709740a073a47197417031))).map Grid.toRows)
private def box27686_31_gram117_run0 : Option (Grid 12) := box27686_31_gram117_run0Rows.map Grid.ofRows
private theorem box27686_31_gram117_run0_eq : (box27686_31_gram116_left.bind (run row27686Orientation.signs 18 0xa094a98398739870974087a380a3a341403190734371a04143709740a073a47197417031)) = box27686_31_gram117_run0 := by decide +kernel

private theorem box27686_31_gram117_run : box27686_31_gram116_left.bind (run row27686Orientation.signs 18 0xa094a98398739870974087a380a3a341403190734371a04143709740a073a47197417031) = box27686_31_gram117_run0 :=
  box27686_31_gram117_run0_eq

def box27686_31_gram117 : Tree 12 := .close 18 0xa094a98398739870974087a380a3a341403190734371a04143709740a073a47197417031
private theorem box27686_31_gram117_checked : box27686_31_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram117_run (by decide +kernel)

private def box27686_31_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram116_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_31_gram118_run0 : Option (Grid 12) := box27686_31_gram118_run0Rows.map Grid.ofRows
private theorem box27686_31_gram118_run0_eq : (box27686_31_gram116_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031)) = box27686_31_gram118_run0 := by decide +kernel

private theorem box27686_31_gram118_run : box27686_31_gram116_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031) = box27686_31_gram118_run0 :=
  box27686_31_gram118_run0_eq

def box27686_31_gram118 : Tree 12 := .close 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031
private theorem box27686_31_gram118_checked : box27686_31_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram118_run (by decide +kernel)

def box27686_31_gram116 : Tree 12 := .split 2 0x435154a1 1 7 (-139492846566683) box27686_31_gram117 box27686_31_gram118
private theorem box27686_31_gram116_checked : box27686_31_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram116_run box27686_31_gram116_left_eq box27686_31_gram116_right_eq box27686_31_gram117_checked box27686_31_gram118_checked

private def box27686_31_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_31_gram119_run0 : Option (Grid 12) := box27686_31_gram119_run0Rows.map Grid.ofRows
private theorem box27686_31_gram119_run0_eq : (box27686_31_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_31_gram119_run0 := by decide +kernel

private theorem box27686_31_gram119_run : box27686_31_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_31_gram119_run0 :=
  box27686_31_gram119_run0_eq

private def box27686_31_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram119_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram119_left : Option (Grid 12) := box27686_31_gram119_leftRows.map Grid.ofRows
private theorem box27686_31_gram119_left_eq : splitChild? row27686Orientation.signs box27686_31_gram119_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram119_left := by decide +kernel

private def box27686_31_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram119_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram119_right : Option (Grid 12) := box27686_31_gram119_rightRows.map Grid.ofRows
private theorem box27686_31_gram119_right_eq : splitChild? row27686Orientation.signs box27686_31_gram119_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram119_right := by decide +kernel

private def box27686_31_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram119_left.bind (run row27686Orientation.signs 14 0x321087a3a271a341403197402130321021a7a4714371327197417031))).map Grid.toRows)
private def box27686_31_gram120_run0 : Option (Grid 12) := box27686_31_gram120_run0Rows.map Grid.ofRows
private theorem box27686_31_gram120_run0_eq : (box27686_31_gram119_left.bind (run row27686Orientation.signs 14 0x321087a3a271a341403197402130321021a7a4714371327197417031)) = box27686_31_gram120_run0 := by decide +kernel

private theorem box27686_31_gram120_run : box27686_31_gram119_left.bind (run row27686Orientation.signs 14 0x321087a3a271a341403197402130321021a7a4714371327197417031) = box27686_31_gram120_run0 :=
  box27686_31_gram120_run0_eq

private def box27686_31_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram120_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram120_left : Option (Grid 12) := box27686_31_gram120_leftRows.map Grid.ofRows
private theorem box27686_31_gram120_left_eq : splitChild? row27686Orientation.signs box27686_31_gram120_run0 0 0 3 7 (10520234941155) false = box27686_31_gram120_left := by decide +kernel

private def box27686_31_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram120_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram120_right : Option (Grid 12) := box27686_31_gram120_rightRows.map Grid.ofRows
private theorem box27686_31_gram120_right_eq : splitChild? row27686Orientation.signs box27686_31_gram120_run0 0 0 3 7 (10520234941155) true = box27686_31_gram120_right := by decide +kernel

private def box27686_31_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram120_left.bind (run row27686Orientation.signs 18 0xa094a983a073a341a4909870a98390738073a3419870974087a3a0739073807343717031))).map Grid.toRows)
private def box27686_31_gram121_run0 : Option (Grid 12) := box27686_31_gram121_run0Rows.map Grid.ofRows
private theorem box27686_31_gram121_run0_eq : (box27686_31_gram120_left.bind (run row27686Orientation.signs 18 0xa094a983a073a341a4909870a98390738073a3419870974087a3a0739073807343717031)) = box27686_31_gram121_run0 := by decide +kernel

private theorem box27686_31_gram121_run : box27686_31_gram120_left.bind (run row27686Orientation.signs 18 0xa094a983a073a341a4909870a98390738073a3419870974087a3a0739073807343717031) = box27686_31_gram121_run0 :=
  box27686_31_gram121_run0_eq

def box27686_31_gram121 : Tree 12 := .close 18 0xa094a983a073a341a4909870a98390738073a3419870974087a3a0739073807343717031
private theorem box27686_31_gram121_checked : box27686_31_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram121_run (by decide +kernel)

private def box27686_31_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram120_right.bind (run row27686Orientation.signs 12 0x73a88793a32198709740213087a3a2739073807332717031))).map Grid.toRows)
private def box27686_31_gram122_run0 : Option (Grid 12) := box27686_31_gram122_run0Rows.map Grid.ofRows
private theorem box27686_31_gram122_run0_eq : (box27686_31_gram120_right.bind (run row27686Orientation.signs 12 0x73a88793a32198709740213087a3a2739073807332717031)) = box27686_31_gram122_run0 := by decide +kernel

private theorem box27686_31_gram122_run : box27686_31_gram120_right.bind (run row27686Orientation.signs 12 0x73a88793a32198709740213087a3a2739073807332717031) = box27686_31_gram122_run0 :=
  box27686_31_gram122_run0_eq

def box27686_31_gram122 : Tree 12 := .close 12 0x73a88793a32198709740213087a3a2739073807332717031
private theorem box27686_31_gram122_checked : box27686_31_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram122_run (by decide +kernel)

def box27686_31_gram120 : Tree 12 := .split 14 0x321087a3a271a341403197402130321021a7a4714371327197417031 3 7 (10520234941155) box27686_31_gram121 box27686_31_gram122
private theorem box27686_31_gram120_checked : box27686_31_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram120_run box27686_31_gram120_left_eq box27686_31_gram120_right_eq box27686_31_gram121_checked box27686_31_gram122_checked

private def box27686_31_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram119_right.bind (run row27686Orientation.signs 4 0xa341a47143719741))).map Grid.toRows)
private def box27686_31_gram123_run0 : Option (Grid 12) := box27686_31_gram123_run0Rows.map Grid.ofRows
private theorem box27686_31_gram123_run0_eq : (box27686_31_gram119_right.bind (run row27686Orientation.signs 4 0xa341a47143719741)) = box27686_31_gram123_run0 := by decide +kernel

private theorem box27686_31_gram123_run : box27686_31_gram119_right.bind (run row27686Orientation.signs 4 0xa341a47143719741) = box27686_31_gram123_run0 :=
  box27686_31_gram123_run0_eq

private def box27686_31_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram123_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram123_left : Option (Grid 12) := box27686_31_gram123_leftRows.map Grid.ofRows
private theorem box27686_31_gram123_left_eq : splitChild? row27686Orientation.signs box27686_31_gram123_run0 0 0 3 7 (10520234941155) false = box27686_31_gram123_left := by decide +kernel

private def box27686_31_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram123_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram123_right : Option (Grid 12) := box27686_31_gram123_rightRows.map Grid.ofRows
private theorem box27686_31_gram123_right_eq : splitChild? row27686Orientation.signs box27686_31_gram123_run0 0 0 3 7 (10520234941155) true = box27686_31_gram123_right := by decide +kernel

private def box27686_31_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram123_left.bind (run row27686Orientation.signs 4 0x9073974040317031))).map Grid.toRows)
private def box27686_31_gram124_run0 : Option (Grid 12) := box27686_31_gram124_run0Rows.map Grid.ofRows
private theorem box27686_31_gram124_run0_eq : (box27686_31_gram123_left.bind (run row27686Orientation.signs 4 0x9073974040317031)) = box27686_31_gram124_run0 := by decide +kernel

private theorem box27686_31_gram124_run : box27686_31_gram123_left.bind (run row27686Orientation.signs 4 0x9073974040317031) = box27686_31_gram124_run0 :=
  box27686_31_gram124_run0_eq

private def box27686_31_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram124_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram124_left : Option (Grid 12) := box27686_31_gram124_leftRows.map Grid.ofRows
private theorem box27686_31_gram124_left_eq : splitChild? row27686Orientation.signs box27686_31_gram124_run0 0 0 1 10 (108857933793623) false = box27686_31_gram124_left := by decide +kernel

private def box27686_31_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram124_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram124_right : Option (Grid 12) := box27686_31_gram124_rightRows.map Grid.ofRows
private theorem box27686_31_gram124_right_eq : splitChild? row27686Orientation.signs box27686_31_gram124_run0 0 0 1 10 (108857933793623) true = box27686_31_gram124_right := by decide +kernel

private def box27686_31_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram124_left.bind (run row27686Orientation.signs 8 0xa094a983987087a380a3a073a471a341))).map Grid.toRows)
private def box27686_31_gram125_run0 : Option (Grid 12) := box27686_31_gram125_run0Rows.map Grid.ofRows
private theorem box27686_31_gram125_run0_eq : (box27686_31_gram124_left.bind (run row27686Orientation.signs 8 0xa094a983987087a380a3a073a471a341)) = box27686_31_gram125_run0 := by decide +kernel

private theorem box27686_31_gram125_run : box27686_31_gram124_left.bind (run row27686Orientation.signs 8 0xa094a983987087a380a3a073a471a341) = box27686_31_gram125_run0 :=
  box27686_31_gram125_run0_eq

def box27686_31_gram125 : Tree 12 := .close 8 0xa094a983987087a380a3a073a471a341
private theorem box27686_31_gram125_checked : box27686_31_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram125_run (by decide +kernel)

private def box27686_31_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram124_right.bind (run row27686Orientation.signs 17 0xa094a9839873a341a49097a387a38793a983a3419870a94087a380a3a073a471a341))).map Grid.toRows)
private def box27686_31_gram126_run0 : Option (Grid 12) := box27686_31_gram126_run0Rows.map Grid.ofRows
private theorem box27686_31_gram126_run0_eq : (box27686_31_gram124_right.bind (run row27686Orientation.signs 17 0xa094a9839873a341a49097a387a38793a983a3419870a94087a380a3a073a471a341)) = box27686_31_gram126_run0 := by decide +kernel

private theorem box27686_31_gram126_run : box27686_31_gram124_right.bind (run row27686Orientation.signs 17 0xa094a9839873a341a49097a387a38793a983a3419870a94087a380a3a073a471a341) = box27686_31_gram126_run0 :=
  box27686_31_gram126_run0_eq

def box27686_31_gram126 : Tree 12 := .close 17 0xa094a9839873a341a49097a387a38793a983a3419870a94087a380a3a073a471a341
private theorem box27686_31_gram126_checked : box27686_31_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram126_run (by decide +kernel)

def box27686_31_gram124 : Tree 12 := .split 4 0x9073974040317031 1 10 (108857933793623) box27686_31_gram125 box27686_31_gram126
private theorem box27686_31_gram124_checked : box27686_31_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram124_run box27686_31_gram124_left_eq box27686_31_gram124_right_eq box27686_31_gram125_checked box27686_31_gram126_checked

private def box27686_31_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram123_right.bind (run row27686Orientation.signs 14 0x73a8879398739870974087a390738073a3414031974087a343717031))).map Grid.toRows)
private def box27686_31_gram127_run0 : Option (Grid 12) := box27686_31_gram127_run0Rows.map Grid.ofRows
private theorem box27686_31_gram127_run0_eq : (box27686_31_gram123_right.bind (run row27686Orientation.signs 14 0x73a8879398739870974087a390738073a3414031974087a343717031)) = box27686_31_gram127_run0 := by decide +kernel

private theorem box27686_31_gram127_run : box27686_31_gram123_right.bind (run row27686Orientation.signs 14 0x73a8879398739870974087a390738073a3414031974087a343717031) = box27686_31_gram127_run0 :=
  box27686_31_gram127_run0_eq

def box27686_31_gram127 : Tree 12 := .close 14 0x73a8879398739870974087a390738073a3414031974087a343717031
private theorem box27686_31_gram127_checked : box27686_31_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram127_run (by decide +kernel)

def box27686_31_gram123 : Tree 12 := .split 4 0xa341a47143719741 3 7 (10520234941155) box27686_31_gram124 box27686_31_gram127
private theorem box27686_31_gram123_checked : box27686_31_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram123_run box27686_31_gram123_left_eq box27686_31_gram123_right_eq box27686_31_gram124_checked box27686_31_gram127_checked

def box27686_31_gram119 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139492846566683) box27686_31_gram120 box27686_31_gram123
private theorem box27686_31_gram119_checked : box27686_31_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram119_run box27686_31_gram119_left_eq box27686_31_gram119_right_eq box27686_31_gram120_checked box27686_31_gram123_checked

def box27686_31_gram115 : Tree 12 := .split 1 0x9173 1 10 (97653386698533) box27686_31_gram116 box27686_31_gram119
private theorem box27686_31_gram115_checked : box27686_31_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram115_run box27686_31_gram115_left_eq box27686_31_gram115_right_eq box27686_31_gram116_checked box27686_31_gram119_checked

def box27686_31_gram95 : Tree 12 := .split 1 0xa471 3 7 (-1196154629920) box27686_31_gram96 box27686_31_gram115
private theorem box27686_31_gram95_checked : box27686_31_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram95_run box27686_31_gram95_left_eq box27686_31_gram95_right_eq box27686_31_gram96_checked box27686_31_gram115_checked

def box27686_31_gram93 : Tree 12 := .split 0 0x0 1 7 (-158923212244651) box27686_31_gram94 box27686_31_gram95
private theorem box27686_31_gram93_checked : box27686_31_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram75_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram93_run box27686_31_gram93_left_eq box27686_31_gram93_right_eq box27686_31_gram94_checked box27686_31_gram95_checked

def box27686_31_gram75 : Tree 12 := .split 0 0x0 1 10 (75244292508352) box27686_31_gram76 box27686_31_gram93
theorem box27686_31_gram75_checked : box27686_31_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram75_run box27686_31_gram75_left_eq box27686_31_gram75_right_eq box27686_31_gram76_checked box27686_31_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
