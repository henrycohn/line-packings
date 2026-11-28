module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_1_gram112_run : box27679_1_gram62_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram62_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram62_right

private def box27679_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram62_right 0 0 3 4 (163772071847990) false).map Grid.toRows)
private def box27679_1_gram112_left : Option (Grid 12) := box27679_1_gram112_leftRows.map Grid.ofRows
private theorem box27679_1_gram112_left_eq : splitChild? row27679Orientation.signs box27679_1_gram62_right 0 0 3 4 (163772071847990) false = box27679_1_gram112_left := by decide +kernel

private def box27679_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram62_right 0 0 3 4 (163772071847990) true).map Grid.toRows)
private def box27679_1_gram112_right : Option (Grid 12) := box27679_1_gram112_rightRows.map Grid.ofRows
private theorem box27679_1_gram112_right_eq : splitChild? row27679Orientation.signs box27679_1_gram62_right 0 0 3 4 (163772071847990) true = box27679_1_gram112_right := by decide +kernel

private def box27679_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram112_left.bind (run row27679Orientation.signs 7 0xa8b7b781b741b184b19391434031))).map Grid.toRows)
private def box27679_1_gram113_run0 : Option (Grid 12) := box27679_1_gram113_run0Rows.map Grid.ofRows
private theorem box27679_1_gram113_run0_eq : (box27679_1_gram112_left.bind (run row27679Orientation.signs 7 0xa8b7b781b741b184b19391434031)) = box27679_1_gram113_run0 := by decide +kernel

private theorem box27679_1_gram113_run : box27679_1_gram112_left.bind (run row27679Orientation.signs 7 0xa8b7b781b741b184b19391434031) = box27679_1_gram113_run0 :=
  box27679_1_gram113_run0_eq

private def box27679_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram113_run0 0 0 1 7 (-36462344935457) false).map Grid.toRows)
private def box27679_1_gram113_left : Option (Grid 12) := box27679_1_gram113_leftRows.map Grid.ofRows
private theorem box27679_1_gram113_left_eq : splitChild? row27679Orientation.signs box27679_1_gram113_run0 0 0 1 7 (-36462344935457) false = box27679_1_gram113_left := by decide +kernel

private def box27679_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram113_run0 0 0 1 7 (-36462344935457) true).map Grid.toRows)
private def box27679_1_gram113_right : Option (Grid 12) := box27679_1_gram113_rightRows.map Grid.ofRows
private theorem box27679_1_gram113_right_eq : splitChild? row27679Orientation.signs box27679_1_gram113_run0 0 0 1 7 (-36462344935457) true = box27679_1_gram113_right := by decide +kernel

private theorem box27679_1_gram114_run : box27679_1_gram113_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram113_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram113_left

private def box27679_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram113_left 0 0 3 4 (143394730295796) false).map Grid.toRows)
private def box27679_1_gram114_left : Option (Grid 12) := box27679_1_gram114_leftRows.map Grid.ofRows
private theorem box27679_1_gram114_left_eq : splitChild? row27679Orientation.signs box27679_1_gram113_left 0 0 3 4 (143394730295796) false = box27679_1_gram114_left := by decide +kernel

private def box27679_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram113_left 0 0 3 4 (143394730295796) true).map Grid.toRows)
private def box27679_1_gram114_right : Option (Grid 12) := box27679_1_gram114_rightRows.map Grid.ofRows
private theorem box27679_1_gram114_right_eq : splitChild? row27679Orientation.signs box27679_1_gram113_left 0 0 3 4 (143394730295796) true = box27679_1_gram114_right := by decide +kernel

private def box27679_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram114_left.bind (run row27679Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box27679_1_gram115_run0 : Option (Grid 12) := box27679_1_gram115_run0Rows.map Grid.ofRows
private theorem box27679_1_gram115_run0_eq : (box27679_1_gram114_left.bind (run row27679Orientation.signs 2 0x91434031)) = box27679_1_gram115_run0 := by decide +kernel

private theorem box27679_1_gram115_run : box27679_1_gram114_left.bind (run row27679Orientation.signs 2 0x91434031) = box27679_1_gram115_run0 :=
  box27679_1_gram115_run0_eq

private def box27679_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram115_run0 0 0 1 7 (-47353150288366) false).map Grid.toRows)
private def box27679_1_gram115_left : Option (Grid 12) := box27679_1_gram115_leftRows.map Grid.ofRows
private theorem box27679_1_gram115_left_eq : splitChild? row27679Orientation.signs box27679_1_gram115_run0 0 0 1 7 (-47353150288366) false = box27679_1_gram115_left := by decide +kernel

private def box27679_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram115_run0 0 0 1 7 (-47353150288366) true).map Grid.toRows)
private def box27679_1_gram115_right : Option (Grid 12) := box27679_1_gram115_rightRows.map Grid.ofRows
private theorem box27679_1_gram115_right_eq : splitChild? row27679Orientation.signs box27679_1_gram115_run0 0 0 1 7 (-47353150288366) true = box27679_1_gram115_right := by decide +kernel

private def box27679_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram115_left.bind (run row27679Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27679_1_gram116_run0 : Option (Grid 12) := box27679_1_gram116_run0Rows.map Grid.ofRows
private theorem box27679_1_gram116_run0_eq : (box27679_1_gram115_left.bind (run row27679Orientation.signs 1 0x9741)) = box27679_1_gram116_run0 := by decide +kernel

private theorem box27679_1_gram116_run : box27679_1_gram115_left.bind (run row27679Orientation.signs 1 0x9741) = box27679_1_gram116_run0 :=
  box27679_1_gram116_run0_eq

private def box27679_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram116_run0 0 0 3 4 (133206059519699) false).map Grid.toRows)
private def box27679_1_gram116_left : Option (Grid 12) := box27679_1_gram116_leftRows.map Grid.ofRows
private theorem box27679_1_gram116_left_eq : splitChild? row27679Orientation.signs box27679_1_gram116_run0 0 0 3 4 (133206059519699) false = box27679_1_gram116_left := by decide +kernel

private def box27679_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram116_run0 0 0 3 4 (133206059519699) true).map Grid.toRows)
private def box27679_1_gram116_right : Option (Grid 12) := box27679_1_gram116_rightRows.map Grid.ofRows
private theorem box27679_1_gram116_right_eq : splitChild? row27679Orientation.signs box27679_1_gram116_run0 0 0 3 4 (133206059519699) true = box27679_1_gram116_right := by decide +kernel

private def box27679_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram116_left.bind (run row27679Orientation.signs 32 0x70627681867186b960a9617575a3b67375639843a062a6327632b781a97184713270762060a9a3976197a097a187a0878193a973a65398436072974170319840a397a387914390438043734170414031))).map Grid.toRows)
private def box27679_1_gram117_run0 : Option (Grid 12) := box27679_1_gram117_run0Rows.map Grid.ofRows
private theorem box27679_1_gram117_run0_eq : (box27679_1_gram116_left.bind (run row27679Orientation.signs 32 0x70627681867186b960a9617575a3b67375639843a062a6327632b781a97184713270762060a9a3976197a097a187a0878193a973a65398436072974170319840a397a387914390438043734170414031)) = box27679_1_gram117_run0 := by decide +kernel

private def box27679_1_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram117_run0.bind (run row27679Orientation.signs 8 0x70627681867186b960a9617575a3b673))).map Grid.toRows)
private def box27679_1_gram117_run32 : Option (Grid 12) := box27679_1_gram117_run32Rows.map Grid.ofRows
private theorem box27679_1_gram117_run32_eq : (box27679_1_gram117_run0.bind (run row27679Orientation.signs 8 0x70627681867186b960a9617575a3b673)) = box27679_1_gram117_run32 := by decide +kernel

private theorem box27679_1_gram117_run : box27679_1_gram116_left.bind (run row27679Orientation.signs 40 0x70627681867186b960a9617575a3b67375639843a062a6327632b781a97184713270762060a9a3976197a097a187a0878193a973a65398436072974170319840a397a387914390438043734170414031) = box27679_1_gram117_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x70627681867186b960a9617575a3b67375639843a062a6327632b781a97184713270762060a9a3976197a097a187a0878193a973a65398436072974170319840a397a387914390438043734170414031 box27679_1_gram117_run0_eq (box27679_1_gram117_run32_eq)

def box27679_1_gram117 : Tree 12 := .close 40 0x70627681867186b960a9617575a3b67375639843a062a6327632b781a97184713270762060a9a3976197a097a187a0878193a973a65398436072974170319840a397a387914390438043734170414031
private theorem box27679_1_gram117_checked : box27679_1_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram117_run (by decide +kernel)

private def box27679_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram116_right.bind (run row27679Orientation.signs 21 0xa176a175617575a3a67361737563a36276323270a397a653974170417031a397a3877653914373414031))).map Grid.toRows)
private def box27679_1_gram118_run0 : Option (Grid 12) := box27679_1_gram118_run0Rows.map Grid.ofRows
private theorem box27679_1_gram118_run0_eq : (box27679_1_gram116_right.bind (run row27679Orientation.signs 21 0xa176a175617575a3a67361737563a36276323270a397a653974170417031a397a3877653914373414031)) = box27679_1_gram118_run0 := by decide +kernel

private theorem box27679_1_gram118_run : box27679_1_gram116_right.bind (run row27679Orientation.signs 21 0xa176a175617575a3a67361737563a36276323270a397a653974170417031a397a3877653914373414031) = box27679_1_gram118_run0 :=
  box27679_1_gram118_run0_eq

def box27679_1_gram118 : Tree 12 := .close 21 0xa176a175617575a3a67361737563a36276323270a397a653974170417031a397a3877653914373414031
private theorem box27679_1_gram118_checked : box27679_1_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram118_run (by decide +kernel)

def box27679_1_gram116 : Tree 12 := .split 1 0x9741 3 4 (133206059519699) box27679_1_gram117 box27679_1_gram118
private theorem box27679_1_gram116_checked : box27679_1_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram115_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram116_run box27679_1_gram116_left_eq box27679_1_gram116_right_eq box27679_1_gram117_checked box27679_1_gram118_checked

private def box27679_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram115_right.bind (run row27679Orientation.signs 32 0x7320738532655273526375813271213085ba32a6a653a871b5718571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b7815471974173417041))).map Grid.toRows)
private def box27679_1_gram119_run0 : Option (Grid 12) := box27679_1_gram119_run0Rows.map Grid.ofRows
private theorem box27679_1_gram119_run0_eq : (box27679_1_gram115_right.bind (run row27679Orientation.signs 32 0x7320738532655273526375813271213085ba32a6a653a871b5718571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b7815471974173417041)) = box27679_1_gram119_run0 := by decide +kernel

private def box27679_1_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram119_run0.bind (run row27679Orientation.signs 4 0x7320738532655273))).map Grid.toRows)
private def box27679_1_gram119_run32 : Option (Grid 12) := box27679_1_gram119_run32Rows.map Grid.ofRows
private theorem box27679_1_gram119_run32_eq : (box27679_1_gram119_run0.bind (run row27679Orientation.signs 4 0x7320738532655273)) = box27679_1_gram119_run32 := by decide +kernel

private theorem box27679_1_gram119_run : box27679_1_gram115_right.bind (run row27679Orientation.signs 36 0x7320738532655273526375813271213085ba32a6a653a871b5718571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b7815471974173417041) = box27679_1_gram119_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x7320738532655273526375813271213085ba32a6a653a871b5718571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b7815471974173417041 box27679_1_gram119_run0_eq (box27679_1_gram119_run32_eq)

def box27679_1_gram119 : Tree 12 := .close 36 0x7320738532655273526375813271213085ba32a6a653a871b5718571a371a3413270a387a17575a375a1b781a47153417031a8b7a397a387a187a175b174b7815471974173417041
private theorem box27679_1_gram119_checked : box27679_1_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram119_run (by decide +kernel)

def box27679_1_gram115 : Tree 12 := .split 2 0x91434031 1 7 (-47353150288366) box27679_1_gram116 box27679_1_gram119
private theorem box27679_1_gram115_checked : box27679_1_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram114_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram115_run box27679_1_gram115_left_eq box27679_1_gram115_right_eq box27679_1_gram116_checked box27679_1_gram119_checked

private def box27679_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram114_right.bind (run row27679Orientation.signs 6 0xb1939140b384914373414031))).map Grid.toRows)
private def box27679_1_gram120_run0 : Option (Grid 12) := box27679_1_gram120_run0Rows.map Grid.ofRows
private theorem box27679_1_gram120_run0_eq : (box27679_1_gram114_right.bind (run row27679Orientation.signs 6 0xb1939140b384914373414031)) = box27679_1_gram120_run0 := by decide +kernel

private theorem box27679_1_gram120_run : box27679_1_gram114_right.bind (run row27679Orientation.signs 6 0xb1939140b384914373414031) = box27679_1_gram120_run0 :=
  box27679_1_gram120_run0_eq

private def box27679_1_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram120_run0 0 0 1 7 (-47353150288366) false).map Grid.toRows)
private def box27679_1_gram120_left : Option (Grid 12) := box27679_1_gram120_leftRows.map Grid.ofRows
private theorem box27679_1_gram120_left_eq : splitChild? row27679Orientation.signs box27679_1_gram120_run0 0 0 1 7 (-47353150288366) false = box27679_1_gram120_left := by decide +kernel

private def box27679_1_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram120_run0 0 0 1 7 (-47353150288366) true).map Grid.toRows)
private def box27679_1_gram120_right : Option (Grid 12) := box27679_1_gram120_rightRows.map Grid.ofRows
private theorem box27679_1_gram120_right_eq : splitChild? row27679Orientation.signs box27679_1_gram120_run0 0 0 1 7 (-47353150288366) true = box27679_1_gram120_right := by decide +kernel

private def box27679_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram120_left.bind (run row27679Orientation.signs 32 0x1063607276b1b7816031b1a561a5a17575a3a6737563b571a371a3415341a17575a3b57375a15471a17561737563763253413270a397a387a187765354719741734170417031))).map Grid.toRows)
private def box27679_1_gram121_run0 : Option (Grid 12) := box27679_1_gram121_run0Rows.map Grid.ofRows
private theorem box27679_1_gram121_run0_eq : (box27679_1_gram120_left.bind (run row27679Orientation.signs 32 0x1063607276b1b7816031b1a561a5a17575a3a6737563b571a371a3415341a17575a3b57375a15471a17561737563763253413270a397a387a187765354719741734170417031)) = box27679_1_gram121_run0 := by decide +kernel

private def box27679_1_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram121_run0.bind (run row27679Orientation.signs 3 0x1063607276b1))).map Grid.toRows)
private def box27679_1_gram121_run32 : Option (Grid 12) := box27679_1_gram121_run32Rows.map Grid.ofRows
private theorem box27679_1_gram121_run32_eq : (box27679_1_gram121_run0.bind (run row27679Orientation.signs 3 0x1063607276b1)) = box27679_1_gram121_run32 := by decide +kernel

private theorem box27679_1_gram121_run : box27679_1_gram120_left.bind (run row27679Orientation.signs 35 0x1063607276b1b7816031b1a561a5a17575a3a6737563b571a371a3415341a17575a3b57375a15471a17561737563763253413270a397a387a187765354719741734170417031) = box27679_1_gram121_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x1063607276b1b7816031b1a561a5a17575a3a6737563b571a371a3415341a17575a3b57375a15471a17561737563763253413270a397a387a187765354719741734170417031 box27679_1_gram121_run0_eq (box27679_1_gram121_run32_eq)

def box27679_1_gram121 : Tree 12 := .close 35 0x1063607276b1b7816031b1a561a5a17575a3a6737563b571a371a3415341a17575a3b57375a15471a17561737563763253413270a397a387a187765354719741734170417031
private theorem box27679_1_gram121_checked : box27679_1_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram120_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram121_run (by decide +kernel)

private def box27679_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram120_right.bind (run row27679Orientation.signs 22 0xa17575a37563763275a1a34153413210a187a17521737653a47132702130a8b7a187b7815471734170417031))).map Grid.toRows)
private def box27679_1_gram122_run0 : Option (Grid 12) := box27679_1_gram122_run0Rows.map Grid.ofRows
private theorem box27679_1_gram122_run0_eq : (box27679_1_gram120_right.bind (run row27679Orientation.signs 22 0xa17575a37563763275a1a34153413210a187a17521737653a47132702130a8b7a187b7815471734170417031)) = box27679_1_gram122_run0 := by decide +kernel

private theorem box27679_1_gram122_run : box27679_1_gram120_right.bind (run row27679Orientation.signs 22 0xa17575a37563763275a1a34153413210a187a17521737653a47132702130a8b7a187b7815471734170417031) = box27679_1_gram122_run0 :=
  box27679_1_gram122_run0_eq

def box27679_1_gram122 : Tree 12 := .close 22 0xa17575a37563763275a1a34153413210a187a17521737653a47132702130a8b7a187b7815471734170417031
private theorem box27679_1_gram122_checked : box27679_1_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram120_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram122_run (by decide +kernel)

def box27679_1_gram120 : Tree 12 := .split 6 0xb1939140b384914373414031 1 7 (-47353150288366) box27679_1_gram121 box27679_1_gram122
private theorem box27679_1_gram120_checked : box27679_1_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram114_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram120_run box27679_1_gram120_left_eq box27679_1_gram120_right_eq box27679_1_gram121_checked box27679_1_gram122_checked

def box27679_1_gram114 : Tree 12 := .split 0 0x0 3 4 (143394730295796) box27679_1_gram115 box27679_1_gram120
private theorem box27679_1_gram114_checked : box27679_1_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram114_run box27679_1_gram114_left_eq box27679_1_gram114_right_eq box27679_1_gram115_checked box27679_1_gram120_checked

private def box27679_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram113_right.bind (run row27679Orientation.signs 25 0x82718230213032a6a653a341a3b8a487a187a175b38475a1a871a471847153418031a8b7a187a17481748043b78184715471))).map Grid.toRows)
private def box27679_1_gram123_run0 : Option (Grid 12) := box27679_1_gram123_run0Rows.map Grid.ofRows
private theorem box27679_1_gram123_run0_eq : (box27679_1_gram113_right.bind (run row27679Orientation.signs 25 0x82718230213032a6a653a341a3b8a487a187a175b38475a1a871a471847153418031a8b7a187a17481748043b78184715471)) = box27679_1_gram123_run0 := by decide +kernel

private theorem box27679_1_gram123_run : box27679_1_gram113_right.bind (run row27679Orientation.signs 25 0x82718230213032a6a653a341a3b8a487a187a175b38475a1a871a471847153418031a8b7a187a17481748043b78184715471) = box27679_1_gram123_run0 :=
  box27679_1_gram123_run0_eq

def box27679_1_gram123 : Tree 12 := .close 25 0x82718230213032a6a653a341a3b8a487a187a175b38475a1a871a471847153418031a8b7a187a17481748043b78184715471
private theorem box27679_1_gram123_checked : box27679_1_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram113_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram123_run (by decide +kernel)

def box27679_1_gram113 : Tree 12 := .split 7 0xa8b7b781b741b184b19391434031 1 7 (-36462344935457) box27679_1_gram114 box27679_1_gram123
private theorem box27679_1_gram113_checked : box27679_1_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram113_run box27679_1_gram113_left_eq box27679_1_gram113_right_eq box27679_1_gram114_checked box27679_1_gram123_checked

private def box27679_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram112_right.bind (run row27679Orientation.signs 12 0x3270a8b77094b781b74197417031b184b193914373414031))).map Grid.toRows)
private def box27679_1_gram124_run0 : Option (Grid 12) := box27679_1_gram124_run0Rows.map Grid.ofRows
private theorem box27679_1_gram124_run0_eq : (box27679_1_gram112_right.bind (run row27679Orientation.signs 12 0x3270a8b77094b781b74197417031b184b193914373414031)) = box27679_1_gram124_run0 := by decide +kernel

private theorem box27679_1_gram124_run : box27679_1_gram112_right.bind (run row27679Orientation.signs 12 0x3270a8b77094b781b74197417031b184b193914373414031) = box27679_1_gram124_run0 :=
  box27679_1_gram124_run0_eq

private def box27679_1_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram124_run0 0 0 1 7 (-36462344935457) false).map Grid.toRows)
private def box27679_1_gram124_left : Option (Grid 12) := box27679_1_gram124_leftRows.map Grid.ofRows
private theorem box27679_1_gram124_left_eq : splitChild? row27679Orientation.signs box27679_1_gram124_run0 0 0 1 7 (-36462344935457) false = box27679_1_gram124_left := by decide +kernel

private def box27679_1_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram124_run0 0 0 1 7 (-36462344935457) true).map Grid.toRows)
private def box27679_1_gram124_right : Option (Grid 12) := box27679_1_gram124_rightRows.map Grid.ofRows
private theorem box27679_1_gram124_right_eq : splitChild? row27679Orientation.signs box27679_1_gram124_run0 0 0 1 7 (-36462344935457) true = box27679_1_gram124_right := by decide +kernel

private def box27679_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram124_left.bind (run row27679Orientation.signs 14 0x71a5a1757563763232102173327021303210a1872173703273417031))).map Grid.toRows)
private def box27679_1_gram125_run0 : Option (Grid 12) := box27679_1_gram125_run0Rows.map Grid.ofRows
private theorem box27679_1_gram125_run0_eq : (box27679_1_gram124_left.bind (run row27679Orientation.signs 14 0x71a5a1757563763232102173327021303210a1872173703273417031)) = box27679_1_gram125_run0 := by decide +kernel

private theorem box27679_1_gram125_run : box27679_1_gram124_left.bind (run row27679Orientation.signs 14 0x71a5a1757563763232102173327021303210a1872173703273417031) = box27679_1_gram125_run0 :=
  box27679_1_gram125_run0_eq

def box27679_1_gram125 : Tree 12 := .close 14 0x71a5a1757563763232102173327021303210a1872173703273417031
private theorem box27679_1_gram125_checked : box27679_1_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram124_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram125_run (by decide +kernel)

private def box27679_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram124_right.bind (run row27679Orientation.signs 23 0xa763a653a382a63276327381a37182713271a3417341534121303210a187a1747183827381732173547143717341))).map Grid.toRows)
private def box27679_1_gram126_run0 : Option (Grid 12) := box27679_1_gram126_run0Rows.map Grid.ofRows
private theorem box27679_1_gram126_run0_eq : (box27679_1_gram124_right.bind (run row27679Orientation.signs 23 0xa763a653a382a63276327381a37182713271a3417341534121303210a187a1747183827381732173547143717341)) = box27679_1_gram126_run0 := by decide +kernel

private theorem box27679_1_gram126_run : box27679_1_gram124_right.bind (run row27679Orientation.signs 23 0xa763a653a382a63276327381a37182713271a3417341534121303210a187a1747183827381732173547143717341) = box27679_1_gram126_run0 :=
  box27679_1_gram126_run0_eq

def box27679_1_gram126 : Tree 12 := .close 23 0xa763a653a382a63276327381a37182713271a3417341534121303210a187a1747183827381732173547143717341
private theorem box27679_1_gram126_checked : box27679_1_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram124_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram126_run (by decide +kernel)

def box27679_1_gram124 : Tree 12 := .split 12 0x3270a8b77094b781b74197417031b184b193914373414031 1 7 (-36462344935457) box27679_1_gram125 box27679_1_gram126
private theorem box27679_1_gram124_checked : box27679_1_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram112_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram124_run box27679_1_gram124_left_eq box27679_1_gram124_right_eq box27679_1_gram125_checked box27679_1_gram126_checked

def box27679_1_gram112 : Tree 12 := .split 0 0x0 3 4 (163772071847990) box27679_1_gram113 box27679_1_gram124
theorem box27679_1_gram112_checked : box27679_1_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram62_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram112_run box27679_1_gram112_left_eq box27679_1_gram112_right_eq box27679_1_gram113_checked box27679_1_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
