module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram112_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_23_gram113_run0 : Option (Grid 12) := box27686_23_gram113_run0Rows.map Grid.ofRows
private theorem box27686_23_gram113_run0_eq : (box27686_23_gram112_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_23_gram113_run0 := by decide +kernel

private theorem box27686_23_gram113_run : box27686_23_gram112_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_23_gram113_run0 :=
  box27686_23_gram113_run0_eq

private def box27686_23_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram113_run0 0 0 1 10 (162676291391895) false).map Grid.toRows)
private def box27686_23_gram113_left : Option (Grid 12) := box27686_23_gram113_leftRows.map Grid.ofRows
private theorem box27686_23_gram113_left_eq : splitChild? row27686Orientation.signs box27686_23_gram113_run0 0 0 1 10 (162676291391895) false = box27686_23_gram113_left := by decide +kernel

private def box27686_23_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram113_run0 0 0 1 10 (162676291391895) true).map Grid.toRows)
private def box27686_23_gram113_right : Option (Grid 12) := box27686_23_gram113_rightRows.map Grid.ofRows
private theorem box27686_23_gram113_right_eq : splitChild? row27686Orientation.signs box27686_23_gram113_run0 0 0 1 10 (162676291391895) true = box27686_23_gram113_right := by decide +kernel

private theorem box27686_23_gram114_run : box27686_23_gram113_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram113_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram113_left

private def box27686_23_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram113_left 0 0 1 7 (-162676291391896) false).map Grid.toRows)
private def box27686_23_gram114_left : Option (Grid 12) := box27686_23_gram114_leftRows.map Grid.ofRows
private theorem box27686_23_gram114_left_eq : splitChild? row27686Orientation.signs box27686_23_gram113_left 0 0 1 7 (-162676291391896) false = box27686_23_gram114_left := by decide +kernel

private def box27686_23_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram113_left 0 0 1 7 (-162676291391896) true).map Grid.toRows)
private def box27686_23_gram114_right : Option (Grid 12) := box27686_23_gram114_rightRows.map Grid.ofRows
private theorem box27686_23_gram114_right_eq : splitChild? row27686Orientation.signs box27686_23_gram113_left 0 0 1 7 (-162676291391896) true = box27686_23_gram114_right := by decide +kernel

private def box27686_23_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram114_left.bind (run row27686Orientation.signs 7 0x435154a1a4717130703171307031))).map Grid.toRows)
private def box27686_23_gram115_run0 : Option (Grid 12) := box27686_23_gram115_run0Rows.map Grid.ofRows
private theorem box27686_23_gram115_run0_eq : (box27686_23_gram114_left.bind (run row27686Orientation.signs 7 0x435154a1a4717130703171307031)) = box27686_23_gram115_run0 := by decide +kernel

private theorem box27686_23_gram115_run : box27686_23_gram114_left.bind (run row27686Orientation.signs 7 0x435154a1a4717130703171307031) = box27686_23_gram115_run0 :=
  box27686_23_gram115_run0_eq

private def box27686_23_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram115_run0 0 0 3 7 (-52174765499981) false).map Grid.toRows)
private def box27686_23_gram115_left : Option (Grid 12) := box27686_23_gram115_leftRows.map Grid.ofRows
private theorem box27686_23_gram115_left_eq : splitChild? row27686Orientation.signs box27686_23_gram115_run0 0 0 3 7 (-52174765499981) false = box27686_23_gram115_left := by decide +kernel

private def box27686_23_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram115_run0 0 0 3 7 (-52174765499981) true).map Grid.toRows)
private def box27686_23_gram115_right : Option (Grid 12) := box27686_23_gram115_rightRows.map Grid.ofRows
private theorem box27686_23_gram115_right_eq : splitChild? row27686Orientation.signs box27686_23_gram115_run0 0 0 3 7 (-52174765499981) true = box27686_23_gram115_right := by decide +kernel

private def box27686_23_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram115_left.bind (run row27686Orientation.signs 27 0x73a887939870974087a380a3879390737341a04170319870a4709740713087a380a3a3417341a041703140317130a073437170317130))).map Grid.toRows)
private def box27686_23_gram116_run0 : Option (Grid 12) := box27686_23_gram116_run0Rows.map Grid.ofRows
private theorem box27686_23_gram116_run0_eq : (box27686_23_gram115_left.bind (run row27686Orientation.signs 27 0x73a887939870974087a380a3879390737341a04170319870a4709740713087a380a3a3417341a041703140317130a073437170317130)) = box27686_23_gram116_run0 := by decide +kernel

private theorem box27686_23_gram116_run : box27686_23_gram115_left.bind (run row27686Orientation.signs 27 0x73a887939870974087a380a3879390737341a04170319870a4709740713087a380a3a3417341a041703140317130a073437170317130) = box27686_23_gram116_run0 :=
  box27686_23_gram116_run0_eq

def box27686_23_gram116 : Tree 12 := .close 27 0x73a887939870974087a380a3879390737341a04170319870a4709740713087a380a3a3417341a041703140317130a073437170317130
private theorem box27686_23_gram116_checked : box27686_23_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram116_run (by decide +kernel)

private def box27686_23_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram115_right.bind (run row27686Orientation.signs 16 0x8793987080a3a0419740403187a39073a4714371a34170319740713070317130))).map Grid.toRows)
private def box27686_23_gram117_run0 : Option (Grid 12) := box27686_23_gram117_run0Rows.map Grid.ofRows
private theorem box27686_23_gram117_run0_eq : (box27686_23_gram115_right.bind (run row27686Orientation.signs 16 0x8793987080a3a0419740403187a39073a4714371a34170319740713070317130)) = box27686_23_gram117_run0 := by decide +kernel

private theorem box27686_23_gram117_run : box27686_23_gram115_right.bind (run row27686Orientation.signs 16 0x8793987080a3a0419740403187a39073a4714371a34170319740713070317130) = box27686_23_gram117_run0 :=
  box27686_23_gram117_run0_eq

private def box27686_23_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram117_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram117_left : Option (Grid 12) := box27686_23_gram117_leftRows.map Grid.ofRows
private theorem box27686_23_gram117_left_eq : splitChild? row27686Orientation.signs box27686_23_gram117_run0 0 0 1 10 (139903880076989) false = box27686_23_gram117_left := by decide +kernel

private def box27686_23_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram117_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram117_right : Option (Grid 12) := box27686_23_gram117_rightRows.map Grid.ofRows
private theorem box27686_23_gram117_right_eq : splitChild? row27686Orientation.signs box27686_23_gram117_run0 0 0 1 10 (139903880076989) true = box27686_23_gram117_right := by decide +kernel

private def box27686_23_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram117_left.bind (run row27686Orientation.signs 21 0x73a88793987073a887938073987087a380a387938073a341a041987087a380a387938073a471a3419870))).map Grid.toRows)
private def box27686_23_gram118_run0 : Option (Grid 12) := box27686_23_gram118_run0Rows.map Grid.ofRows
private theorem box27686_23_gram118_run0_eq : (box27686_23_gram117_left.bind (run row27686Orientation.signs 21 0x73a88793987073a887938073987087a380a387938073a341a041987087a380a387938073a471a3419870)) = box27686_23_gram118_run0 := by decide +kernel

private theorem box27686_23_gram118_run : box27686_23_gram117_left.bind (run row27686Orientation.signs 21 0x73a88793987073a887938073987087a380a387938073a341a041987087a380a387938073a471a3419870) = box27686_23_gram118_run0 :=
  box27686_23_gram118_run0_eq

def box27686_23_gram118 : Tree 12 := .close 21 0x73a88793987073a887938073987087a380a387938073a341a041987087a380a387938073a471a3419870
private theorem box27686_23_gram118_checked : box27686_23_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram118_run (by decide +kernel)

private def box27686_23_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram117_right.bind (run row27686Orientation.signs 4 0x9870807380a3a041))).map Grid.toRows)
private def box27686_23_gram119_run0 : Option (Grid 12) := box27686_23_gram119_run0Rows.map Grid.ofRows
private theorem box27686_23_gram119_run0_eq : (box27686_23_gram117_right.bind (run row27686Orientation.signs 4 0x9870807380a3a041)) = box27686_23_gram119_run0 := by decide +kernel

private theorem box27686_23_gram119_run : box27686_23_gram117_right.bind (run row27686Orientation.signs 4 0x9870807380a3a041) = box27686_23_gram119_run0 :=
  box27686_23_gram119_run0_eq

private def box27686_23_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram119_run0 0 0 3 7 (-40338589158086) false).map Grid.toRows)
private def box27686_23_gram119_left : Option (Grid 12) := box27686_23_gram119_leftRows.map Grid.ofRows
private theorem box27686_23_gram119_left_eq : splitChild? row27686Orientation.signs box27686_23_gram119_run0 0 0 3 7 (-40338589158086) false = box27686_23_gram119_left := by decide +kernel

private def box27686_23_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram119_run0 0 0 3 7 (-40338589158086) true).map Grid.toRows)
private def box27686_23_gram119_right : Option (Grid 12) := box27686_23_gram119_rightRows.map Grid.ofRows
private theorem box27686_23_gram119_right_eq : splitChild? row27686Orientation.signs box27686_23_gram119_run0 0 0 3 7 (-40338589158086) true = box27686_23_gram119_right := by decide +kernel

private def box27686_23_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram119_left.bind (run row27686Orientation.signs 4 0x73a8879373a88793))).map Grid.toRows)
private def box27686_23_gram120_run0 : Option (Grid 12) := box27686_23_gram120_run0Rows.map Grid.ofRows
private theorem box27686_23_gram120_run0_eq : (box27686_23_gram119_left.bind (run row27686Orientation.signs 4 0x73a8879373a88793)) = box27686_23_gram120_run0 := by decide +kernel

private theorem box27686_23_gram120_run : box27686_23_gram119_left.bind (run row27686Orientation.signs 4 0x73a8879373a88793) = box27686_23_gram120_run0 :=
  box27686_23_gram120_run0_eq

def box27686_23_gram120 : Tree 12 := .close 4 0x73a8879373a88793
private theorem box27686_23_gram120_checked : box27686_23_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram120_run (by decide +kernel)

private def box27686_23_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram119_right.bind (run row27686Orientation.signs 7 0x73a8879373a88793974070317130))).map Grid.toRows)
private def box27686_23_gram121_run0 : Option (Grid 12) := box27686_23_gram121_run0Rows.map Grid.ofRows
private theorem box27686_23_gram121_run0_eq : (box27686_23_gram119_right.bind (run row27686Orientation.signs 7 0x73a8879373a88793974070317130)) = box27686_23_gram121_run0 := by decide +kernel

private theorem box27686_23_gram121_run : box27686_23_gram119_right.bind (run row27686Orientation.signs 7 0x73a8879373a88793974070317130) = box27686_23_gram121_run0 :=
  box27686_23_gram121_run0_eq

def box27686_23_gram121 : Tree 12 := .close 7 0x73a8879373a88793974070317130
private theorem box27686_23_gram121_checked : box27686_23_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram121_run (by decide +kernel)

def box27686_23_gram119 : Tree 12 := .split 4 0x9870807380a3a041 3 7 (-40338589158086) box27686_23_gram120 box27686_23_gram121
private theorem box27686_23_gram119_checked : box27686_23_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram119_run box27686_23_gram119_left_eq box27686_23_gram119_right_eq box27686_23_gram120_checked box27686_23_gram121_checked

def box27686_23_gram117 : Tree 12 := .split 16 0x8793987080a3a0419740403187a39073a4714371a34170319740713070317130 1 10 (139903880076989) box27686_23_gram118 box27686_23_gram119
private theorem box27686_23_gram117_checked : box27686_23_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram117_run box27686_23_gram117_left_eq box27686_23_gram117_right_eq box27686_23_gram118_checked box27686_23_gram119_checked

def box27686_23_gram115 : Tree 12 := .split 7 0x435154a1a4717130703171307031 3 7 (-52174765499981) box27686_23_gram116 box27686_23_gram117
private theorem box27686_23_gram115_checked : box27686_23_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram115_run box27686_23_gram115_left_eq box27686_23_gram115_right_eq box27686_23_gram116_checked box27686_23_gram117_checked

private def box27686_23_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram114_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram122_run0 : Option (Grid 12) := box27686_23_gram122_run0Rows.map Grid.ofRows
private theorem box27686_23_gram122_run0_eq : (box27686_23_gram114_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_23_gram122_run0 := by decide +kernel

private theorem box27686_23_gram122_run : box27686_23_gram114_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_23_gram122_run0 :=
  box27686_23_gram122_run0_eq

private def box27686_23_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram122_run0 0 0 1 7 (-139903880076991) false).map Grid.toRows)
private def box27686_23_gram122_left : Option (Grid 12) := box27686_23_gram122_leftRows.map Grid.ofRows
private theorem box27686_23_gram122_left_eq : splitChild? row27686Orientation.signs box27686_23_gram122_run0 0 0 1 7 (-139903880076991) false = box27686_23_gram122_left := by decide +kernel

private def box27686_23_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram122_run0 0 0 1 7 (-139903880076991) true).map Grid.toRows)
private def box27686_23_gram122_right : Option (Grid 12) := box27686_23_gram122_rightRows.map Grid.ofRows
private theorem box27686_23_gram122_right_eq : splitChild? row27686Orientation.signs box27686_23_gram122_run0 0 0 1 7 (-139903880076991) true = box27686_23_gram122_right := by decide +kernel

private def box27686_23_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram122_left.bind (run row27686Orientation.signs 7 0x9173974073417031403143717341))).map Grid.toRows)
private def box27686_23_gram123_run0 : Option (Grid 12) := box27686_23_gram123_run0Rows.map Grid.ofRows
private theorem box27686_23_gram123_run0_eq : (box27686_23_gram122_left.bind (run row27686Orientation.signs 7 0x9173974073417031403143717341)) = box27686_23_gram123_run0 := by decide +kernel

private theorem box27686_23_gram123_run : box27686_23_gram122_left.bind (run row27686Orientation.signs 7 0x9173974073417031403143717341) = box27686_23_gram123_run0 :=
  box27686_23_gram123_run0_eq

private def box27686_23_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram123_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram123_left : Option (Grid 12) := box27686_23_gram123_leftRows.map Grid.ofRows
private theorem box27686_23_gram123_left_eq : splitChild? row27686Orientation.signs box27686_23_gram123_run0 0 0 1 10 (139903880076989) false = box27686_23_gram123_left := by decide +kernel

private def box27686_23_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram123_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram123_right : Option (Grid 12) := box27686_23_gram123_rightRows.map Grid.ofRows
private theorem box27686_23_gram123_right_eq : splitChild? row27686Orientation.signs box27686_23_gram123_run0 0 0 1 10 (139903880076989) true = box27686_23_gram123_right := by decide +kernel

private def box27686_23_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram123_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_23_gram124_run0 : Option (Grid 12) := box27686_23_gram124_run0Rows.map Grid.ofRows
private theorem box27686_23_gram124_run0_eq : (box27686_23_gram123_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_23_gram124_run0 := by decide +kernel

private theorem box27686_23_gram124_run : box27686_23_gram123_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_23_gram124_run0 :=
  box27686_23_gram124_run0_eq

private def box27686_23_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram124_run0 0 0 1 7 (-151290085734444) false).map Grid.toRows)
private def box27686_23_gram124_left : Option (Grid 12) := box27686_23_gram124_leftRows.map Grid.ofRows
private theorem box27686_23_gram124_left_eq : splitChild? row27686Orientation.signs box27686_23_gram124_run0 0 0 1 7 (-151290085734444) false = box27686_23_gram124_left := by decide +kernel

private def box27686_23_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram124_run0 0 0 1 7 (-151290085734444) true).map Grid.toRows)
private def box27686_23_gram124_right : Option (Grid 12) := box27686_23_gram124_rightRows.map Grid.ofRows
private theorem box27686_23_gram124_right_eq : splitChild? row27686Orientation.signs box27686_23_gram124_run0 0 0 1 7 (-151290085734444) true = box27686_23_gram124_right := by decide +kernel

private def box27686_23_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram124_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031))).map Grid.toRows)
private def box27686_23_gram125_run0 : Option (Grid 12) := box27686_23_gram125_run0Rows.map Grid.ofRows
private theorem box27686_23_gram125_run0_eq : (box27686_23_gram124_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031)) = box27686_23_gram125_run0 := by decide +kernel

private theorem box27686_23_gram125_run : box27686_23_gram124_left.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031) = box27686_23_gram125_run0 :=
  box27686_23_gram125_run0_eq

def box27686_23_gram125 : Tree 12 := .close 9 0x73a887939870974087a380a3a37173417031
private theorem box27686_23_gram125_checked : box27686_23_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram125_run (by decide +kernel)

private def box27686_23_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram124_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031))).map Grid.toRows)
private def box27686_23_gram126_run0 : Option (Grid 12) := box27686_23_gram126_run0Rows.map Grid.ofRows
private theorem box27686_23_gram126_run0_eq : (box27686_23_gram124_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031)) = box27686_23_gram126_run0 := by decide +kernel

private theorem box27686_23_gram126_run : box27686_23_gram124_right.bind (run row27686Orientation.signs 9 0x73a887939870974087a380a3a37173417031) = box27686_23_gram126_run0 :=
  box27686_23_gram126_run0_eq

def box27686_23_gram126 : Tree 12 := .close 9 0x73a887939870974087a380a3a37173417031
private theorem box27686_23_gram126_checked : box27686_23_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram126_run (by decide +kernel)

def box27686_23_gram124 : Tree 12 := .split 2 0xa041a471 1 7 (-151290085734444) box27686_23_gram125 box27686_23_gram126
private theorem box27686_23_gram124_checked : box27686_23_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram124_run box27686_23_gram124_left_eq box27686_23_gram124_right_eq box27686_23_gram125_checked box27686_23_gram126_checked

private def box27686_23_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram123_right.bind (run row27686Orientation.signs 4 0x8091504154a1a471))).map Grid.toRows)
private def box27686_23_gram127_run0 : Option (Grid 12) := box27686_23_gram127_run0Rows.map Grid.ofRows
private theorem box27686_23_gram127_run0_eq : (box27686_23_gram123_right.bind (run row27686Orientation.signs 4 0x8091504154a1a471)) = box27686_23_gram127_run0 := by decide +kernel

private theorem box27686_23_gram127_run : box27686_23_gram123_right.bind (run row27686Orientation.signs 4 0x8091504154a1a471) = box27686_23_gram127_run0 :=
  box27686_23_gram127_run0_eq

private def box27686_23_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram127_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram127_left : Option (Grid 12) := box27686_23_gram127_leftRows.map Grid.ofRows
private theorem box27686_23_gram127_left_eq : splitChild? row27686Orientation.signs box27686_23_gram127_run0 0 0 1 10 (151290085734442) false = box27686_23_gram127_left := by decide +kernel

private def box27686_23_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram127_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram127_right : Option (Grid 12) := box27686_23_gram127_rightRows.map Grid.ofRows
private theorem box27686_23_gram127_right_eq : splitChild? row27686Orientation.signs box27686_23_gram127_run0 0 0 1 10 (151290085734442) true = box27686_23_gram127_right := by decide +kernel

private def box27686_23_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram127_left.bind (run row27686Orientation.signs 5 0x981080a3a341a041a051))).map Grid.toRows)
private def box27686_23_gram128_run0 : Option (Grid 12) := box27686_23_gram128_run0Rows.map Grid.ofRows
private theorem box27686_23_gram128_run0_eq : (box27686_23_gram127_left.bind (run row27686Orientation.signs 5 0x981080a3a341a041a051)) = box27686_23_gram128_run0 := by decide +kernel

private theorem box27686_23_gram128_run : box27686_23_gram127_left.bind (run row27686Orientation.signs 5 0x981080a3a341a041a051) = box27686_23_gram128_run0 :=
  box27686_23_gram128_run0_eq

private def box27686_23_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram128_run0 0 0 1 7 (-151290085734444) false).map Grid.toRows)
private def box27686_23_gram128_left : Option (Grid 12) := box27686_23_gram128_leftRows.map Grid.ofRows
private theorem box27686_23_gram128_left_eq : splitChild? row27686Orientation.signs box27686_23_gram128_run0 0 0 1 7 (-151290085734444) false = box27686_23_gram128_left := by decide +kernel

private def box27686_23_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram128_run0 0 0 1 7 (-151290085734444) true).map Grid.toRows)
private def box27686_23_gram128_right : Option (Grid 12) := box27686_23_gram128_rightRows.map Grid.ofRows
private theorem box27686_23_gram128_right_eq : splitChild? row27686Orientation.signs box27686_23_gram128_run0 0 0 1 7 (-151290085734444) true = box27686_23_gram128_right := by decide +kernel

private def box27686_23_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram128_left.bind (run row27686Orientation.signs 25 0xa9b8ba81a940b198b193987391739740b39887a3a9839873a341a041703140319870974087a39073a471a371437173417031))).map Grid.toRows)
private def box27686_23_gram129_run0 : Option (Grid 12) := box27686_23_gram129_run0Rows.map Grid.ofRows
private theorem box27686_23_gram129_run0_eq : (box27686_23_gram128_left.bind (run row27686Orientation.signs 25 0xa9b8ba81a940b198b193987391739740b39887a3a9839873a341a041703140319870974087a39073a471a371437173417031)) = box27686_23_gram129_run0 := by decide +kernel

private theorem box27686_23_gram129_run : box27686_23_gram128_left.bind (run row27686Orientation.signs 25 0xa9b8ba81a940b198b193987391739740b39887a3a9839873a341a041703140319870974087a39073a471a371437173417031) = box27686_23_gram129_run0 :=
  box27686_23_gram129_run0_eq

def box27686_23_gram129 : Tree 12 := .close 25 0xa9b8ba81a940b198b193987391739740b39887a3a9839873a341a041703140319870974087a39073a471a371437173417031
private theorem box27686_23_gram129_checked : box27686_23_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram128_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram129_run (by decide +kernel)

private def box27686_23_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram128_right.bind (run row27686Orientation.signs 31 0xa9b8ba81a940b198b1939083987391738173809197409140b39880a3908398739173a041804170314031984084a787a387938493a983a471a37143717341))).map Grid.toRows)
private def box27686_23_gram130_run0 : Option (Grid 12) := box27686_23_gram130_run0Rows.map Grid.ofRows
private theorem box27686_23_gram130_run0_eq : (box27686_23_gram128_right.bind (run row27686Orientation.signs 31 0xa9b8ba81a940b198b1939083987391738173809197409140b39880a3908398739173a041804170314031984084a787a387938493a983a471a37143717341)) = box27686_23_gram130_run0 := by decide +kernel

private theorem box27686_23_gram130_run : box27686_23_gram128_right.bind (run row27686Orientation.signs 31 0xa9b8ba81a940b198b1939083987391738173809197409140b39880a3908398739173a041804170314031984084a787a387938493a983a471a37143717341) = box27686_23_gram130_run0 :=
  box27686_23_gram130_run0_eq

def box27686_23_gram130 : Tree 12 := .close 31 0xa9b8ba81a940b198b1939083987391738173809197409140b39880a3908398739173a041804170314031984084a787a387938493a983a471a37143717341
private theorem box27686_23_gram130_checked : box27686_23_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram128_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram130_run (by decide +kernel)

def box27686_23_gram128 : Tree 12 := .split 5 0x981080a3a341a041a051 1 7 (-151290085734444) box27686_23_gram129 box27686_23_gram130
private theorem box27686_23_gram128_checked : box27686_23_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram128_run box27686_23_gram128_left_eq box27686_23_gram128_right_eq box27686_23_gram129_checked box27686_23_gram130_checked

private def box27686_23_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram127_right.bind (run row27686Orientation.signs 8 0x981087a380a3a341a041a471a451a051))).map Grid.toRows)
private def box27686_23_gram131_run0 : Option (Grid 12) := box27686_23_gram131_run0Rows.map Grid.ofRows
private theorem box27686_23_gram131_run0_eq : (box27686_23_gram127_right.bind (run row27686Orientation.signs 8 0x981087a380a3a341a041a471a451a051)) = box27686_23_gram131_run0 := by decide +kernel

private theorem box27686_23_gram131_run : box27686_23_gram127_right.bind (run row27686Orientation.signs 8 0x981087a380a3a341a041a471a451a051) = box27686_23_gram131_run0 :=
  box27686_23_gram131_run0_eq

private def box27686_23_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram131_run0 0 0 1 7 (-151290085734444) false).map Grid.toRows)
private def box27686_23_gram131_left : Option (Grid 12) := box27686_23_gram131_leftRows.map Grid.ofRows
private theorem box27686_23_gram131_left_eq : splitChild? row27686Orientation.signs box27686_23_gram131_run0 0 0 1 7 (-151290085734444) false = box27686_23_gram131_left := by decide +kernel

private def box27686_23_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram131_run0 0 0 1 7 (-151290085734444) true).map Grid.toRows)
private def box27686_23_gram131_right : Option (Grid 12) := box27686_23_gram131_rightRows.map Grid.ofRows
private theorem box27686_23_gram131_right_eq : splitChild? row27686Orientation.signs box27686_23_gram131_run0 0 0 1 7 (-151290085734444) true = box27686_23_gram131_right := by decide +kernel

private def box27686_23_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram131_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81b19887a3b19398739173a9409740b398a98398739073a471a37173417031))).map Grid.toRows)
private def box27686_23_gram132_run0 : Option (Grid 12) := box27686_23_gram132_run0Rows.map Grid.ofRows
private theorem box27686_23_gram132_run0_eq : (box27686_23_gram131_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81b19887a3b19398739173a9409740b398a98398739073a471a37173417031)) = box27686_23_gram132_run0 := by decide +kernel

private theorem box27686_23_gram132_run : box27686_23_gram131_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81b19887a3b19398739173a9409740b398a98398739073a471a37173417031) = box27686_23_gram132_run0 :=
  box27686_23_gram132_run0_eq

def box27686_23_gram132 : Tree 12 := .close 18 0xa9b89873ba81b19887a3b19398739173a9409740b398a98398739073a471a37173417031
private theorem box27686_23_gram132_checked : box27686_23_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram131_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram132_run (by decide +kernel)

private def box27686_23_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram131_right.bind (run row27686Orientation.signs 12 0x40a9a9b8ba81a940b198b193b398a97398739173a4717341))).map Grid.toRows)
private def box27686_23_gram133_run0 : Option (Grid 12) := box27686_23_gram133_run0Rows.map Grid.ofRows
private theorem box27686_23_gram133_run0_eq : (box27686_23_gram131_right.bind (run row27686Orientation.signs 12 0x40a9a9b8ba81a940b198b193b398a97398739173a4717341)) = box27686_23_gram133_run0 := by decide +kernel

private theorem box27686_23_gram133_run : box27686_23_gram131_right.bind (run row27686Orientation.signs 12 0x40a9a9b8ba81a940b198b193b398a97398739173a4717341) = box27686_23_gram133_run0 :=
  box27686_23_gram133_run0_eq

def box27686_23_gram133 : Tree 12 := .close 12 0x40a9a9b8ba81a940b198b193b398a97398739173a4717341
private theorem box27686_23_gram133_checked : box27686_23_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram133_run (by decide +kernel)

def box27686_23_gram131 : Tree 12 := .split 8 0x981087a380a3a341a041a471a451a051 1 7 (-151290085734444) box27686_23_gram132 box27686_23_gram133
private theorem box27686_23_gram131_checked : box27686_23_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram131_run box27686_23_gram131_left_eq box27686_23_gram131_right_eq box27686_23_gram132_checked box27686_23_gram133_checked

def box27686_23_gram127 : Tree 12 := .split 4 0x8091504154a1a471 1 10 (151290085734442) box27686_23_gram128 box27686_23_gram131
private theorem box27686_23_gram127_checked : box27686_23_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram127_run box27686_23_gram127_left_eq box27686_23_gram127_right_eq box27686_23_gram128_checked box27686_23_gram131_checked

def box27686_23_gram123 : Tree 12 := .split 7 0x9173974073417031403143717341 1 10 (139903880076989) box27686_23_gram124 box27686_23_gram127
private theorem box27686_23_gram123_checked : box27686_23_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram122_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram123_run box27686_23_gram123_left_eq box27686_23_gram123_right_eq box27686_23_gram124_checked box27686_23_gram127_checked

private def box27686_23_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram122_right.bind (run row27686Orientation.signs 13 0x87939740a9419741734198318431703140319143a47143717341))).map Grid.toRows)
private def box27686_23_gram134_run0 : Option (Grid 12) := box27686_23_gram134_run0Rows.map Grid.ofRows
private theorem box27686_23_gram134_run0_eq : (box27686_23_gram122_right.bind (run row27686Orientation.signs 13 0x87939740a9419741734198318431703140319143a47143717341)) = box27686_23_gram134_run0 := by decide +kernel

private theorem box27686_23_gram134_run : box27686_23_gram122_right.bind (run row27686Orientation.signs 13 0x87939740a9419741734198318431703140319143a47143717341) = box27686_23_gram134_run0 :=
  box27686_23_gram134_run0_eq

private def box27686_23_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram134_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram134_left : Option (Grid 12) := box27686_23_gram134_leftRows.map Grid.ofRows
private theorem box27686_23_gram134_left_eq : splitChild? row27686Orientation.signs box27686_23_gram134_run0 0 0 1 10 (139903880076989) false = box27686_23_gram134_left := by decide +kernel

private def box27686_23_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram134_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram134_right : Option (Grid 12) := box27686_23_gram134_rightRows.map Grid.ofRows
private theorem box27686_23_gram134_right_eq : splitChild? row27686Orientation.signs box27686_23_gram134_run0 0 0 1 10 (139903880076989) true = box27686_23_gram134_right := by decide +kernel

private theorem box27686_23_gram135_run : box27686_23_gram134_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram134_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram134_left

private def box27686_23_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram134_left 0 0 1 7 (-128517674419538) false).map Grid.toRows)
private def box27686_23_gram135_left : Option (Grid 12) := box27686_23_gram135_leftRows.map Grid.ofRows
private theorem box27686_23_gram135_left_eq : splitChild? row27686Orientation.signs box27686_23_gram134_left 0 0 1 7 (-128517674419538) false = box27686_23_gram135_left := by decide +kernel

private def box27686_23_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram134_left 0 0 1 7 (-128517674419538) true).map Grid.toRows)
private def box27686_23_gram135_right : Option (Grid 12) := box27686_23_gram135_rightRows.map Grid.ofRows
private theorem box27686_23_gram135_right_eq : splitChild? row27686Orientation.signs box27686_23_gram134_left 0 0 1 7 (-128517674419538) true = box27686_23_gram135_right := by decide +kernel

private def box27686_23_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram135_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031))).map Grid.toRows)
private def box27686_23_gram136_run0 : Option (Grid 12) := box27686_23_gram136_run0Rows.map Grid.ofRows
private theorem box27686_23_gram136_run0_eq : (box27686_23_gram135_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031)) = box27686_23_gram136_run0 := by decide +kernel

private theorem box27686_23_gram136_run : box27686_23_gram135_left.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031) = box27686_23_gram136_run0 :=
  box27686_23_gram136_run0_eq

def box27686_23_gram136 : Tree 12 := .close 8 0x73a887939871974087a3a37173417031
private theorem box27686_23_gram136_checked : box27686_23_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram136_run (by decide +kernel)

private def box27686_23_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram135_right.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031))).map Grid.toRows)
private def box27686_23_gram137_run0 : Option (Grid 12) := box27686_23_gram137_run0Rows.map Grid.ofRows
private theorem box27686_23_gram137_run0_eq : (box27686_23_gram135_right.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031)) = box27686_23_gram137_run0 := by decide +kernel

private theorem box27686_23_gram137_run : box27686_23_gram135_right.bind (run row27686Orientation.signs 8 0x73a887939871974087a3a37173417031) = box27686_23_gram137_run0 :=
  box27686_23_gram137_run0_eq

def box27686_23_gram137 : Tree 12 := .close 8 0x73a887939871974087a3a37173417031
private theorem box27686_23_gram137_checked : box27686_23_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram137_run (by decide +kernel)

def box27686_23_gram135 : Tree 12 := .split 0 0x0 1 7 (-128517674419538) box27686_23_gram136 box27686_23_gram137
private theorem box27686_23_gram135_checked : box27686_23_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram135_run box27686_23_gram135_left_eq box27686_23_gram135_right_eq box27686_23_gram136_checked box27686_23_gram137_checked

private def box27686_23_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram134_right.bind (run row27686Orientation.signs 13 0x984080918493984080a3849380918471a04187a375a1a471a371))).map Grid.toRows)
private def box27686_23_gram138_run0 : Option (Grid 12) := box27686_23_gram138_run0Rows.map Grid.ofRows
private theorem box27686_23_gram138_run0_eq : (box27686_23_gram134_right.bind (run row27686Orientation.signs 13 0x984080918493984080a3849380918471a04187a375a1a471a371)) = box27686_23_gram138_run0 := by decide +kernel

private theorem box27686_23_gram138_run : box27686_23_gram134_right.bind (run row27686Orientation.signs 13 0x984080918493984080a3849380918471a04187a375a1a471a371) = box27686_23_gram138_run0 :=
  box27686_23_gram138_run0_eq

private def box27686_23_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram138_run0 0 0 1 7 (-128517674419538) false).map Grid.toRows)
private def box27686_23_gram138_left : Option (Grid 12) := box27686_23_gram138_leftRows.map Grid.ofRows
private theorem box27686_23_gram138_left_eq : splitChild? row27686Orientation.signs box27686_23_gram138_run0 0 0 1 7 (-128517674419538) false = box27686_23_gram138_left := by decide +kernel

private def box27686_23_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram138_run0 0 0 1 7 (-128517674419538) true).map Grid.toRows)
private def box27686_23_gram138_right : Option (Grid 12) := box27686_23_gram138_rightRows.map Grid.ofRows
private theorem box27686_23_gram138_right_eq : splitChild? row27686Orientation.signs box27686_23_gram138_run0 0 0 1 7 (-128517674419538) true = box27686_23_gram138_right := by decide +kernel

private def box27686_23_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram138_left.bind (run row27686Orientation.signs 32 0xb793b75375a15371b3a973a971a9a9b8b7a8b375ba81b781b7a8b1988793b193ba83a9739873917381739740b39887939783987370314031a940974087a375a1a471a371437173417031))).map Grid.toRows)
private def box27686_23_gram139_run0 : Option (Grid 12) := box27686_23_gram139_run0Rows.map Grid.ofRows
private theorem box27686_23_gram139_run0_eq : (box27686_23_gram138_left.bind (run row27686Orientation.signs 32 0xb793b75375a15371b3a973a971a9a9b8b7a8b375ba81b781b7a8b1988793b193ba83a9739873917381739740b39887939783987370314031a940974087a375a1a471a371437173417031)) = box27686_23_gram139_run0 := by decide +kernel

private def box27686_23_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram139_run0.bind (run row27686Orientation.signs 5 0xb793b75375a15371b3a9))).map Grid.toRows)
private def box27686_23_gram139_run32 : Option (Grid 12) := box27686_23_gram139_run32Rows.map Grid.ofRows
private theorem box27686_23_gram139_run32_eq : (box27686_23_gram139_run0.bind (run row27686Orientation.signs 5 0xb793b75375a15371b3a9)) = box27686_23_gram139_run32 := by decide +kernel

private theorem box27686_23_gram139_run : box27686_23_gram138_left.bind (run row27686Orientation.signs 37 0xb793b75375a15371b3a973a971a9a9b8b7a8b375ba81b781b7a8b1988793b193ba83a9739873917381739740b39887939783987370314031a940974087a375a1a471a371437173417031) = box27686_23_gram139_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb793b75375a15371b3a973a971a9a9b8b7a8b375ba81b781b7a8b1988793b193ba83a9739873917381739740b39887939783987370314031a940974087a375a1a471a371437173417031 box27686_23_gram139_run0_eq (box27686_23_gram139_run32_eq)

def box27686_23_gram139 : Tree 12 := .close 37 0xb793b75375a15371b3a973a971a9a9b8b7a8b375ba81b781b7a8b1988793b193ba83a9739873917381739740b39887939783987370314031a940974087a375a1a471a371437173417031
private theorem box27686_23_gram139_checked : box27686_23_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram139_run (by decide +kernel)

private def box27686_23_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram138_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8b198b375a9739873b573527391738173ba81b78132709740b398b198b7948793b19397839873703140319740b39887a398739173904375a1a3715371437173417031))).map Grid.toRows)
private def box27686_23_gram140_run0 : Option (Grid 12) := box27686_23_gram140_run0Rows.map Grid.ofRows
private theorem box27686_23_gram140_run0_eq : (box27686_23_gram138_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8b198b375a9739873b573527391738173ba81b78132709740b398b198b7948793b19397839873703140319740b39887a398739173904375a1a3715371437173417031)) = box27686_23_gram140_run0 := by decide +kernel

private def box27686_23_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram140_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b781b3a9a9b8b7a8b198))).map Grid.toRows)
private def box27686_23_gram140_run32 : Option (Grid 12) := box27686_23_gram140_run32Rows.map Grid.ofRows
private theorem box27686_23_gram140_run32_eq : (box27686_23_gram140_run0.bind (run row27686Orientation.signs 9 0xb265b573b273b753b781b3a9a9b8b7a8b198)) = box27686_23_gram140_run32 := by decide +kernel

private theorem box27686_23_gram140_run : box27686_23_gram138_right.bind (run row27686Orientation.signs 41 0xb265b573b273b753b781b3a9a9b8b7a8b198b375a9739873b573527391738173ba81b78132709740b398b198b7948793b19397839873703140319740b39887a398739173904375a1a3715371437173417031) = box27686_23_gram140_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb265b573b273b753b781b3a9a9b8b7a8b198b375a9739873b573527391738173ba81b78132709740b398b198b7948793b19397839873703140319740b39887a398739173904375a1a3715371437173417031 box27686_23_gram140_run0_eq (box27686_23_gram140_run32_eq)

def box27686_23_gram140 : Tree 12 := .close 41 0xb265b573b273b753b781b3a9a9b8b7a8b198b375a9739873b573527391738173ba81b78132709740b398b198b7948793b19397839873703140319740b39887a398739173904375a1a3715371437173417031
private theorem box27686_23_gram140_checked : box27686_23_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram140_run (by decide +kernel)

def box27686_23_gram138 : Tree 12 := .split 13 0x984080918493984080a3849380918471a04187a375a1a471a371 1 7 (-128517674419538) box27686_23_gram139 box27686_23_gram140
private theorem box27686_23_gram138_checked : box27686_23_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram138_run box27686_23_gram138_left_eq box27686_23_gram138_right_eq box27686_23_gram139_checked box27686_23_gram140_checked

def box27686_23_gram134 : Tree 12 := .split 13 0x87939740a9419741734198318431703140319143a47143717341 1 10 (139903880076989) box27686_23_gram135 box27686_23_gram138
private theorem box27686_23_gram134_checked : box27686_23_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram122_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram134_run box27686_23_gram134_left_eq box27686_23_gram134_right_eq box27686_23_gram135_checked box27686_23_gram138_checked

def box27686_23_gram122 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-139903880076991) box27686_23_gram123 box27686_23_gram134
private theorem box27686_23_gram122_checked : box27686_23_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram122_run box27686_23_gram122_left_eq box27686_23_gram122_right_eq box27686_23_gram123_checked box27686_23_gram134_checked

def box27686_23_gram114 : Tree 12 := .split 0 0x0 1 7 (-162676291391896) box27686_23_gram115 box27686_23_gram122
private theorem box27686_23_gram114_checked : box27686_23_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram114_run box27686_23_gram114_left_eq box27686_23_gram114_right_eq box27686_23_gram115_checked box27686_23_gram122_checked

private def box27686_23_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram113_right.bind (run row27686Orientation.signs 6 0xa931a03175a371a3a451a351))).map Grid.toRows)
private def box27686_23_gram141_run0 : Option (Grid 12) := box27686_23_gram141_run0Rows.map Grid.ofRows
private theorem box27686_23_gram141_run0_eq : (box27686_23_gram113_right.bind (run row27686Orientation.signs 6 0xa931a03175a371a3a451a351)) = box27686_23_gram141_run0 := by decide +kernel

private theorem box27686_23_gram141_run : box27686_23_gram113_right.bind (run row27686Orientation.signs 6 0xa931a03175a371a3a451a351) = box27686_23_gram141_run0 :=
  box27686_23_gram141_run0_eq

private def box27686_23_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram141_run0 0 0 1 7 (-166803215326635) false).map Grid.toRows)
private def box27686_23_gram141_left : Option (Grid 12) := box27686_23_gram141_leftRows.map Grid.ofRows
private theorem box27686_23_gram141_left_eq : splitChild? row27686Orientation.signs box27686_23_gram141_run0 0 0 1 7 (-166803215326635) false = box27686_23_gram141_left := by decide +kernel

private def box27686_23_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram141_run0 0 0 1 7 (-166803215326635) true).map Grid.toRows)
private def box27686_23_gram141_right : Option (Grid 12) := box27686_23_gram141_rightRows.map Grid.ofRows
private theorem box27686_23_gram141_right_eq : splitChild? row27686Orientation.signs box27686_23_gram141_run0 0 0 1 7 (-166803215326635) true = box27686_23_gram141_right := by decide +kernel

private def box27686_23_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram141_left.bind (run row27686Orientation.signs 6 0xa0739541a940a47154717041))).map Grid.toRows)
private def box27686_23_gram142_run0 : Option (Grid 12) := box27686_23_gram142_run0Rows.map Grid.ofRows
private theorem box27686_23_gram142_run0_eq : (box27686_23_gram141_left.bind (run row27686Orientation.signs 6 0xa0739541a940a47154717041)) = box27686_23_gram142_run0 := by decide +kernel

private theorem box27686_23_gram142_run : box27686_23_gram141_left.bind (run row27686Orientation.signs 6 0xa0739541a940a47154717041) = box27686_23_gram142_run0 :=
  box27686_23_gram142_run0_eq

private def box27686_23_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram142_run0 0 0 1 10 (185448702706801) false).map Grid.toRows)
private def box27686_23_gram142_left : Option (Grid 12) := box27686_23_gram142_leftRows.map Grid.ofRows
private theorem box27686_23_gram142_left_eq : splitChild? row27686Orientation.signs box27686_23_gram142_run0 0 0 1 10 (185448702706801) false = box27686_23_gram142_left := by decide +kernel

private def box27686_23_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram142_run0 0 0 1 10 (185448702706801) true).map Grid.toRows)
private def box27686_23_gram142_right : Option (Grid 12) := box27686_23_gram142_rightRows.map Grid.ofRows
private theorem box27686_23_gram142_right_eq : splitChild? row27686Orientation.signs box27686_23_gram142_run0 0 0 1 10 (185448702706801) true = box27686_23_gram142_right := by decide +kernel

private def box27686_23_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram142_left.bind (run row27686Orientation.signs 32 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a1754173417041403197407130437575a175417341704140317130437587a375a17341704140317130437575a17541734171307341704140317130437575a154a1a471a451754170317130))).map Grid.toRows)
private def box27686_23_gram143_run0 : Option (Grid 12) := box27686_23_gram143_run0Rows.map Grid.ofRows
private theorem box27686_23_gram143_run0_eq : (box27686_23_gram142_left.bind (run row27686Orientation.signs 32 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a1754173417041403197407130437575a175417341704140317130437587a375a17341704140317130437575a17541734171307341704140317130437575a154a1a471a451754170317130)) = box27686_23_gram143_run0 := by decide +kernel

private def box27686_23_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram143_run0.bind (run row27686Orientation.signs 32 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a175417341704140319740))).map Grid.toRows)
private def box27686_23_gram143_run32 : Option (Grid 12) := box27686_23_gram143_run32Rows.map Grid.ofRows
private theorem box27686_23_gram143_run32_eq : (box27686_23_gram143_run0.bind (run row27686Orientation.signs 32 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a175417341704140319740)) = box27686_23_gram143_run32 := by decide +kernel

private def box27686_23_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram143_run32.bind (run row27686Orientation.signs 27 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a1))).map Grid.toRows)
private def box27686_23_gram143_run64 : Option (Grid 12) := box27686_23_gram143_run64Rows.map Grid.ofRows
private theorem box27686_23_gram143_run64_eq : (box27686_23_gram143_run32.bind (run row27686Orientation.signs 27 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a1)) = box27686_23_gram143_run64 := by decide +kernel

private theorem box27686_23_gram143_run : box27686_23_gram142_left.bind (run row27686Orientation.signs 91 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a1754173417041403197407130437575a175417341704140317130437587a375a17341704140317130437575a17541734171307341704140317130437575a154a1a471a451754170317130) = box27686_23_gram143_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a1754173417041403197407130437575a175417341704140317130437587a375a17341704140317130437575a17541734171307341704140317130437575a154a1a471a451754170317130 box27686_23_gram143_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a175417341704140319740 box27686_23_gram143_run32_eq (box27686_23_gram143_run64_eq))

private def box27686_23_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram143_run64 0 0 3 7 (-50181722462115) false).map Grid.toRows)
private def box27686_23_gram143_left : Option (Grid 12) := box27686_23_gram143_leftRows.map Grid.ofRows
private theorem box27686_23_gram143_left_eq : splitChild? row27686Orientation.signs box27686_23_gram143_run64 0 0 3 7 (-50181722462115) false = box27686_23_gram143_left := by decide +kernel

private def box27686_23_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram143_run64 0 0 3 7 (-50181722462115) true).map Grid.toRows)
private def box27686_23_gram143_right : Option (Grid 12) := box27686_23_gram143_rightRows.map Grid.ofRows
private theorem box27686_23_gram143_right_eq : splitChild? row27686Orientation.signs box27686_23_gram143_run64 0 0 3 7 (-50181722462115) true = box27686_23_gram143_right := by decide +kernel

private def box27686_23_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram143_left.bind (run row27686Orientation.signs 24 0x807487a380a387938493987380734371a3417341a04170314031a4709740713073a887a38793a0734371734170317130))).map Grid.toRows)
private def box27686_23_gram144_run0 : Option (Grid 12) := box27686_23_gram144_run0Rows.map Grid.ofRows
private theorem box27686_23_gram144_run0_eq : (box27686_23_gram143_left.bind (run row27686Orientation.signs 24 0x807487a380a387938493987380734371a3417341a04170314031a4709740713073a887a38793a0734371734170317130)) = box27686_23_gram144_run0 := by decide +kernel

private theorem box27686_23_gram144_run : box27686_23_gram143_left.bind (run row27686Orientation.signs 24 0x807487a380a387938493987380734371a3417341a04170314031a4709740713073a887a38793a0734371734170317130) = box27686_23_gram144_run0 :=
  box27686_23_gram144_run0_eq

def box27686_23_gram144 : Tree 12 := .close 24 0x807487a380a387938493987380734371a3417341a04170314031a4709740713073a887a38793a0734371734170317130
private theorem box27686_23_gram144_checked : box27686_23_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram143_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram144_run (by decide +kernel)

private def box27686_23_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram143_right.bind (run row27686Orientation.signs 32 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721632153217021a47097407130213063203210b3a9b1a8b39861a587a3a983b783a97398739073a63275a143713271703140316321602143702170974071303210))).map Grid.toRows)
private def box27686_23_gram145_run0 : Option (Grid 12) := box27686_23_gram145_run0Rows.map Grid.ofRows
private theorem box27686_23_gram145_run0_eq : (box27686_23_gram143_right.bind (run row27686Orientation.signs 32 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721632153217021a47097407130213063203210b3a9b1a8b39861a587a3a983b783a97398739073a63275a143713271703140316321602143702170974071303210)) = box27686_23_gram145_run0 := by decide +kernel

private def box27686_23_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram145_run0.bind (run row27686Orientation.signs 32 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721))).map Grid.toRows)
private def box27686_23_gram145_run32 : Option (Grid 12) := box27686_23_gram145_run32Rows.map Grid.ofRows
private theorem box27686_23_gram145_run32_eq : (box27686_23_gram145_run0.bind (run row27686Orientation.signs 32 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721)) = box27686_23_gram145_run32 := by decide +kernel

private def box27686_23_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram145_run32.bind (run row27686Orientation.signs 16 0xb793b783b753b352b53275a1b281528153718271327175415231732197408230))).map Grid.toRows)
private def box27686_23_gram145_run64 : Option (Grid 12) := box27686_23_gram145_run64Rows.map Grid.ofRows
private theorem box27686_23_gram145_run64_eq : (box27686_23_gram145_run32.bind (run row27686Orientation.signs 16 0xb793b783b753b352b53275a1b281528153718271327175415231732197408230)) = box27686_23_gram145_run64 := by decide +kernel

private theorem box27686_23_gram145_run : box27686_23_gram143_right.bind (run row27686Orientation.signs 80 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721632153217021a47097407130213063203210b3a9b1a8b39861a587a3a983b783a97398739073a63275a143713271703140316321602143702170974071303210) = box27686_23_gram145_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721632153217021a47097407130213063203210b3a9b1a8b39861a587a3a983b783a97398739073a63275a143713271703140316321602143702170974071303210 box27686_23_gram145_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721 box27686_23_gram145_run32_eq (box27686_23_gram145_run64_eq))

def box27686_23_gram145 : Tree 12 := .close 80 0xb793b783b753b352b53275a1b28152815371827132717541523173219740823071302130321085b9b3a9a9b8b7a873a8b1a8b19885a781a795b687a380a38793b193ba83a97398739673b57395739173765375a15371a3517541a0414031b721632153217021a47097407130213063203210b3a9b1a8b39861a587a3a983b783a97398739073a63275a143713271703140316321602143702170974071303210
private theorem box27686_23_gram145_checked : box27686_23_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram143_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram145_run (by decide +kernel)

def box27686_23_gram143 : Tree 12 := .split 91 0xb39887937341704140319870974071304375a273907375a132718071754173417041403121709740713061a5437587a38793907375a175417341704140319870974071304375907375a175417341704140317130437580a375a17541a3417341a041704140317130437575a1754173417041403197407130437575a175417341704140317130437587a375a17341704140317130437575a17541734171307341704140317130437575a154a1a471a451754170317130 3 7 (-50181722462115) box27686_23_gram144 box27686_23_gram145
private theorem box27686_23_gram143_checked : box27686_23_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram143_run box27686_23_gram143_left_eq box27686_23_gram143_right_eq box27686_23_gram144_checked box27686_23_gram145_checked

private def box27686_23_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram142_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram146_run0 : Option (Grid 12) := box27686_23_gram146_run0Rows.map Grid.ofRows
private theorem box27686_23_gram146_run0_eq : (box27686_23_gram142_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram146_run0 := by decide +kernel

private theorem box27686_23_gram146_run : box27686_23_gram142_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram146_run0 :=
  box27686_23_gram146_run0_eq

def box27686_23_gram146 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram146_checked : box27686_23_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram142_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram146_run (by decide +kernel)

def box27686_23_gram142 : Tree 12 := .split 6 0xa0739541a940a47154717041 1 10 (185448702706801) box27686_23_gram143 box27686_23_gram146
private theorem box27686_23_gram142_checked : box27686_23_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram141_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram142_run box27686_23_gram142_left_eq box27686_23_gram142_right_eq box27686_23_gram143_checked box27686_23_gram146_checked

private def box27686_23_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram141_right.bind (run row27686Orientation.signs 5 0x97419143437143755471))).map Grid.toRows)
private def box27686_23_gram147_run0 : Option (Grid 12) := box27686_23_gram147_run0Rows.map Grid.ofRows
private theorem box27686_23_gram147_run0_eq : (box27686_23_gram141_right.bind (run row27686Orientation.signs 5 0x97419143437143755471)) = box27686_23_gram147_run0 := by decide +kernel

private theorem box27686_23_gram147_run : box27686_23_gram141_right.bind (run row27686Orientation.signs 5 0x97419143437143755471) = box27686_23_gram147_run0 :=
  box27686_23_gram147_run0_eq

private def box27686_23_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram147_run0 0 0 1 10 (185448702706801) false).map Grid.toRows)
private def box27686_23_gram147_left : Option (Grid 12) := box27686_23_gram147_leftRows.map Grid.ofRows
private theorem box27686_23_gram147_left_eq : splitChild? row27686Orientation.signs box27686_23_gram147_run0 0 0 1 10 (185448702706801) false = box27686_23_gram147_left := by decide +kernel

private def box27686_23_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram147_run0 0 0 1 10 (185448702706801) true).map Grid.toRows)
private def box27686_23_gram147_right : Option (Grid 12) := box27686_23_gram147_rightRows.map Grid.ofRows
private theorem box27686_23_gram147_right_eq : splitChild? row27686Orientation.signs box27686_23_gram147_run0 0 0 1 10 (185448702706801) true = box27686_23_gram147_right := by decide +kernel

private def box27686_23_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram147_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
private def box27686_23_gram148_run0 : Option (Grid 12) := box27686_23_gram148_run0Rows.map Grid.ofRows
private theorem box27686_23_gram148_run0_eq : (box27686_23_gram147_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_23_gram148_run0 := by decide +kernel

private theorem box27686_23_gram148_run : box27686_23_gram147_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_23_gram148_run0 :=
  box27686_23_gram148_run0_eq

private def box27686_23_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram148_run0 0 0 1 7 (-146094265979099) false).map Grid.toRows)
private def box27686_23_gram148_left : Option (Grid 12) := box27686_23_gram148_leftRows.map Grid.ofRows
private theorem box27686_23_gram148_left_eq : splitChild? row27686Orientation.signs box27686_23_gram148_run0 0 0 1 7 (-146094265979099) false = box27686_23_gram148_left := by decide +kernel

private def box27686_23_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram148_run0 0 0 1 7 (-146094265979099) true).map Grid.toRows)
private def box27686_23_gram148_right : Option (Grid 12) := box27686_23_gram148_rightRows.map Grid.ofRows
private theorem box27686_23_gram148_right_eq : splitChild? row27686Orientation.signs box27686_23_gram148_run0 0 0 1 7 (-146094265979099) true = box27686_23_gram148_right := by decide +kernel

private def box27686_23_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram148_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b1939173b398a97398739870974087a380a3a34170314031a940a47143717341))).map Grid.toRows)
private def box27686_23_gram149_run0 : Option (Grid 12) := box27686_23_gram149_run0Rows.map Grid.ofRows
private theorem box27686_23_gram149_run0_eq : (box27686_23_gram148_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b1939173b398a97398739870974087a380a3a34170314031a940a47143717341)) = box27686_23_gram149_run0 := by decide +kernel

private theorem box27686_23_gram149_run : box27686_23_gram148_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b1939173b398a97398739870974087a380a3a34170314031a940a47143717341) = box27686_23_gram149_run0 :=
  box27686_23_gram149_run0_eq

def box27686_23_gram149 : Tree 12 := .close 20 0x73a9a9b8ba81b198b1939173b398a97398739870974087a380a3a34170314031a940a47143717341
private theorem box27686_23_gram149_checked : box27686_23_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram149_run (by decide +kernel)

private def box27686_23_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram148_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a391a381a380a3a973b5738091a341a490b3a9a9b8b7a8ba98ba81b1988793b193a973987391739740b39897839873a031703140319740981087a380a3a983a073914375a1a371437173417031))).map Grid.toRows)
private def box27686_23_gram150_run0 : Option (Grid 12) := box27686_23_gram150_run0Rows.map Grid.ofRows
private theorem box27686_23_gram150_run0_eq : (box27686_23_gram148_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a391a381a380a3a973b5738091a341a490b3a9a9b8b7a8ba98ba81b1988793b193a973987391739740b39897839873a031703140319740981087a380a3a983a073914375a1a371437173417031)) = box27686_23_gram150_run0 := by decide +kernel

private def box27686_23_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram150_run0.bind (run row27686Orientation.signs 11 0x803181b9b1a5917497a391a381a380a3a973b5738091))).map Grid.toRows)
private def box27686_23_gram150_run32 : Option (Grid 12) := box27686_23_gram150_run32Rows.map Grid.ofRows
private theorem box27686_23_gram150_run32_eq : (box27686_23_gram150_run0.bind (run row27686Orientation.signs 11 0x803181b9b1a5917497a391a381a380a3a973b5738091)) = box27686_23_gram150_run32 := by decide +kernel

private theorem box27686_23_gram150_run : box27686_23_gram148_right.bind (run row27686Orientation.signs 43 0x803181b9b1a5917497a391a381a380a3a973b5738091a341a490b3a9a9b8b7a8ba98ba81b1988793b193a973987391739740b39897839873a031703140319740981087a380a3a983a073914375a1a371437173417031) = box27686_23_gram150_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x803181b9b1a5917497a391a381a380a3a973b5738091a341a490b3a9a9b8b7a8ba98ba81b1988793b193a973987391739740b39897839873a031703140319740981087a380a3a983a073914375a1a371437173417031 box27686_23_gram150_run0_eq (box27686_23_gram150_run32_eq)

def box27686_23_gram150 : Tree 12 := .close 43 0x803181b9b1a5917497a391a381a380a3a973b5738091a341a490b3a9a9b8b7a8ba98ba81b1988793b193a973987391739740b39897839873a031703140319740981087a380a3a983a073914375a1a371437173417031
private theorem box27686_23_gram150_checked : box27686_23_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram150_run (by decide +kernel)

def box27686_23_gram148 : Tree 12 := .split 2 0xa931a031 1 7 (-146094265979099) box27686_23_gram149 box27686_23_gram150
private theorem box27686_23_gram148_checked : box27686_23_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram148_run box27686_23_gram148_left_eq box27686_23_gram148_right_eq box27686_23_gram149_checked box27686_23_gram150_checked

private def box27686_23_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram147_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram151_run0 : Option (Grid 12) := box27686_23_gram151_run0Rows.map Grid.ofRows
private theorem box27686_23_gram151_run0_eq : (box27686_23_gram147_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram151_run0 := by decide +kernel

private theorem box27686_23_gram151_run : box27686_23_gram147_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram151_run0 :=
  box27686_23_gram151_run0_eq

def box27686_23_gram151 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram151_checked : box27686_23_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram151_run (by decide +kernel)

def box27686_23_gram147 : Tree 12 := .split 5 0x97419143437143755471 1 10 (185448702706801) box27686_23_gram148 box27686_23_gram151
private theorem box27686_23_gram147_checked : box27686_23_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram141_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram147_run box27686_23_gram147_left_eq box27686_23_gram147_right_eq box27686_23_gram148_checked box27686_23_gram151_checked

def box27686_23_gram141 : Tree 12 := .split 6 0xa931a03175a371a3a451a351 1 7 (-166803215326635) box27686_23_gram142 box27686_23_gram147
private theorem box27686_23_gram141_checked : box27686_23_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram141_run box27686_23_gram141_left_eq box27686_23_gram141_right_eq box27686_23_gram142_checked box27686_23_gram147_checked

def box27686_23_gram113 : Tree 12 := .split 1 0x75a3 1 10 (162676291391895) box27686_23_gram114 box27686_23_gram141
theorem box27686_23_gram113_checked : box27686_23_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram113_run box27686_23_gram113_left_eq box27686_23_gram113_right_eq box27686_23_gram114_checked box27686_23_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
