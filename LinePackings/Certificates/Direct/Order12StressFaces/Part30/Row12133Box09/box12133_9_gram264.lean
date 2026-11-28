module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_9_gram264_run : box12133_9_gram222_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram222_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram222_right

private def box12133_9_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram222_right 0 0 4 8 (99932984032999) false).map Grid.toRows)
private def box12133_9_gram264_left : Option (Grid 12) := box12133_9_gram264_leftRows.map Grid.ofRows
private theorem box12133_9_gram264_left_eq : splitChild? row12133Orientation.signs box12133_9_gram222_right 0 0 4 8 (99932984032999) false = box12133_9_gram264_left := by decide +kernel

private def box12133_9_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram222_right 0 0 4 8 (99932984032999) true).map Grid.toRows)
private def box12133_9_gram264_right : Option (Grid 12) := box12133_9_gram264_rightRows.map Grid.ofRows
private theorem box12133_9_gram264_right_eq : splitChild? row12133Orientation.signs box12133_9_gram222_right 0 0 4 8 (99932984032999) true = box12133_9_gram264_right := by decide +kernel

private def box12133_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram264_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_9_gram265_run0 : Option (Grid 12) := box12133_9_gram265_run0Rows.map Grid.ofRows
private theorem box12133_9_gram265_run0_eq : (box12133_9_gram264_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_9_gram265_run0 := by decide +kernel

private theorem box12133_9_gram265_run : box12133_9_gram264_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_9_gram265_run0 :=
  box12133_9_gram265_run0_eq

private def box12133_9_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram265_run0 0 0 1 10 (161441033371359) false).map Grid.toRows)
private def box12133_9_gram265_left : Option (Grid 12) := box12133_9_gram265_leftRows.map Grid.ofRows
private theorem box12133_9_gram265_left_eq : splitChild? row12133Orientation.signs box12133_9_gram265_run0 0 0 1 10 (161441033371359) false = box12133_9_gram265_left := by decide +kernel

private def box12133_9_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram265_run0 0 0 1 10 (161441033371359) true).map Grid.toRows)
private def box12133_9_gram265_right : Option (Grid 12) := box12133_9_gram265_rightRows.map Grid.ofRows
private theorem box12133_9_gram265_right_eq : splitChild? row12133Orientation.signs box12133_9_gram265_run0 0 0 1 10 (161441033371359) true = box12133_9_gram265_right := by decide +kernel

private theorem box12133_9_gram266_run : box12133_9_gram265_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram265_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram265_left

private def box12133_9_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram265_left 0 0 1 8 (162505405643904) false).map Grid.toRows)
private def box12133_9_gram266_left : Option (Grid 12) := box12133_9_gram266_leftRows.map Grid.ofRows
private theorem box12133_9_gram266_left_eq : splitChild? row12133Orientation.signs box12133_9_gram265_left 0 0 1 8 (162505405643904) false = box12133_9_gram266_left := by decide +kernel

private def box12133_9_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram265_left 0 0 1 8 (162505405643904) true).map Grid.toRows)
private def box12133_9_gram266_right : Option (Grid 12) := box12133_9_gram266_rightRows.map Grid.ofRows
private theorem box12133_9_gram266_right_eq : splitChild? row12133Orientation.signs box12133_9_gram265_left 0 0 1 8 (162505405643904) true = box12133_9_gram266_right := by decide +kernel

private def box12133_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram266_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_9_gram267_run0 : Option (Grid 12) := box12133_9_gram267_run0Rows.map Grid.ofRows
private theorem box12133_9_gram267_run0_eq : (box12133_9_gram266_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_9_gram267_run0 := by decide +kernel

private theorem box12133_9_gram267_run : box12133_9_gram266_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_9_gram267_run0 :=
  box12133_9_gram267_run0_eq

private def box12133_9_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram267_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram267_left : Option (Grid 12) := box12133_9_gram267_leftRows.map Grid.ofRows
private theorem box12133_9_gram267_left_eq : splitChild? row12133Orientation.signs box12133_9_gram267_run0 0 0 4 8 (61625195447456) false = box12133_9_gram267_left := by decide +kernel

private def box12133_9_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram267_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram267_right : Option (Grid 12) := box12133_9_gram267_rightRows.map Grid.ofRows
private theorem box12133_9_gram267_right_eq : splitChild? row12133Orientation.signs box12133_9_gram267_run0 0 0 4 8 (61625195447456) true = box12133_9_gram267_right := by decide +kernel

private def box12133_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram267_left.bind (run row12133Orientation.signs 4 0x90319381b4989184))).map Grid.toRows)
private def box12133_9_gram268_run0 : Option (Grid 12) := box12133_9_gram268_run0Rows.map Grid.ofRows
private theorem box12133_9_gram268_run0_eq : (box12133_9_gram267_left.bind (run row12133Orientation.signs 4 0x90319381b4989184)) = box12133_9_gram268_run0 := by decide +kernel

private theorem box12133_9_gram268_run : box12133_9_gram267_left.bind (run row12133Orientation.signs 4 0x90319381b4989184) = box12133_9_gram268_run0 :=
  box12133_9_gram268_run0_eq

private def box12133_9_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram268_run0 0 0 1 10 (138420428953118) false).map Grid.toRows)
private def box12133_9_gram268_left : Option (Grid 12) := box12133_9_gram268_leftRows.map Grid.ofRows
private theorem box12133_9_gram268_left_eq : splitChild? row12133Orientation.signs box12133_9_gram268_run0 0 0 1 10 (138420428953118) false = box12133_9_gram268_left := by decide +kernel

private def box12133_9_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram268_run0 0 0 1 10 (138420428953118) true).map Grid.toRows)
private def box12133_9_gram268_right : Option (Grid 12) := box12133_9_gram268_rightRows.map Grid.ofRows
private theorem box12133_9_gram268_right_eq : splitChild? row12133Orientation.signs box12133_9_gram268_run0 0 0 1 10 (138420428953118) true = box12133_9_gram268_right := by decide +kernel

private theorem box12133_9_gram269_run : box12133_9_gram268_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram268_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram268_left

private def box12133_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram268_left 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram269_left : Option (Grid 12) := box12133_9_gram269_leftRows.map Grid.ofRows
private theorem box12133_9_gram269_left_eq : splitChild? row12133Orientation.signs box12133_9_gram268_left 0 0 1 8 (140016987361936) false = box12133_9_gram269_left := by decide +kernel

private def box12133_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram268_left 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram269_right : Option (Grid 12) := box12133_9_gram269_rightRows.map Grid.ofRows
private theorem box12133_9_gram269_right_eq : splitChild? row12133Orientation.signs box12133_9_gram268_left 0 0 1 8 (140016987361936) true = box12133_9_gram269_right := by decide +kernel

private def box12133_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram269_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031))).map Grid.toRows)
private def box12133_9_gram270_run0 : Option (Grid 12) := box12133_9_gram270_run0Rows.map Grid.ofRows
private theorem box12133_9_gram270_run0_eq : (box12133_9_gram269_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031)) = box12133_9_gram270_run0 := by decide +kernel

private theorem box12133_9_gram270_run : box12133_9_gram269_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031) = box12133_9_gram270_run0 :=
  box12133_9_gram270_run0_eq

private def box12133_9_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram270_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram270_left : Option (Grid 12) := box12133_9_gram270_leftRows.map Grid.ofRows
private theorem box12133_9_gram270_left_eq : splitChild? row12133Orientation.signs box12133_9_gram270_run0 0 0 4 8 (42471301154685) false = box12133_9_gram270_left := by decide +kernel

private def box12133_9_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram270_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram270_right : Option (Grid 12) := box12133_9_gram270_rightRows.map Grid.ofRows
private theorem box12133_9_gram270_right_eq : splitChild? row12133Orientation.signs box12133_9_gram270_run0 0 0 4 8 (42471301154685) true = box12133_9_gram270_right := by decide +kernel

private def box12133_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram270_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_9_gram271_run0 : Option (Grid 12) := box12133_9_gram271_run0Rows.map Grid.ofRows
private theorem box12133_9_gram271_run0_eq : (box12133_9_gram270_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_9_gram271_run0 := by decide +kernel

private theorem box12133_9_gram271_run : box12133_9_gram270_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_9_gram271_run0 :=
  box12133_9_gram271_run0_eq

def box12133_9_gram271 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_9_gram271_checked : box12133_9_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram270_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram271_run (by decide +kernel)

private def box12133_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram270_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_9_gram272_run0 : Option (Grid 12) := box12133_9_gram272_run0Rows.map Grid.ofRows
private theorem box12133_9_gram272_run0_eq : (box12133_9_gram270_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_9_gram272_run0 := by decide +kernel

private theorem box12133_9_gram272_run : box12133_9_gram270_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_9_gram272_run0 :=
  box12133_9_gram272_run0_eq

def box12133_9_gram272 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_9_gram272_checked : box12133_9_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram270_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram272_run (by decide +kernel)

def box12133_9_gram270 : Tree 12 := .split 6 0xb580b0989084908140818031 4 8 (42471301154685) box12133_9_gram271 box12133_9_gram272
private theorem box12133_9_gram270_checked : box12133_9_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram269_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram270_run box12133_9_gram270_left_eq box12133_9_gram270_right_eq box12133_9_gram271_checked box12133_9_gram272_checked

private def box12133_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram269_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b493b580b0989381a941903193849184438190818031))).map Grid.toRows)
private def box12133_9_gram273_run0 : Option (Grid 12) := box12133_9_gram273_run0Rows.map Grid.ofRows
private theorem box12133_9_gram273_run0_eq : (box12133_9_gram269_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b493b580b0989381a941903193849184438190818031)) = box12133_9_gram273_run0 := by decide +kernel

private theorem box12133_9_gram273_run : box12133_9_gram269_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b493b580b0989381a941903193849184438190818031) = box12133_9_gram273_run0 :=
  box12133_9_gram273_run0_eq

def box12133_9_gram273 : Tree 12 := .close 15 0x805151a951a454b8b493b580b0989381a941903193849184438190818031
private theorem box12133_9_gram273_checked : box12133_9_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram269_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram273_run (by decide +kernel)

def box12133_9_gram269 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram270 box12133_9_gram273
private theorem box12133_9_gram269_checked : box12133_9_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram268_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram269_run box12133_9_gram269_left_eq box12133_9_gram269_right_eq box12133_9_gram270_checked box12133_9_gram273_checked

private def box12133_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram268_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_9_gram274_run0 : Option (Grid 12) := box12133_9_gram274_run0Rows.map Grid.ofRows
private theorem box12133_9_gram274_run0_eq : (box12133_9_gram268_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_9_gram274_run0 := by decide +kernel

private theorem box12133_9_gram274_run : box12133_9_gram268_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_9_gram274_run0 :=
  box12133_9_gram274_run0_eq

private def box12133_9_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram274_run0 0 0 1 8 (138800825332024) false).map Grid.toRows)
private def box12133_9_gram274_left : Option (Grid 12) := box12133_9_gram274_leftRows.map Grid.ofRows
private theorem box12133_9_gram274_left_eq : splitChild? row12133Orientation.signs box12133_9_gram274_run0 0 0 1 8 (138800825332024) false = box12133_9_gram274_left := by decide +kernel

private def box12133_9_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram274_run0 0 0 1 8 (138800825332024) true).map Grid.toRows)
private def box12133_9_gram274_right : Option (Grid 12) := box12133_9_gram274_rightRows.map Grid.ofRows
private theorem box12133_9_gram274_right_eq : splitChild? row12133Orientation.signs box12133_9_gram274_run0 0 0 1 8 (138800825332024) true = box12133_9_gram274_right := by decide +kernel

private def box12133_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram274_left.bind (run row12133Orientation.signs 13 0xa15454835183531053a9539850989384a3919381438190818031))).map Grid.toRows)
private def box12133_9_gram275_run0 : Option (Grid 12) := box12133_9_gram275_run0Rows.map Grid.ofRows
private theorem box12133_9_gram275_run0_eq : (box12133_9_gram274_left.bind (run row12133Orientation.signs 13 0xa15454835183531053a9539850989384a3919381438190818031)) = box12133_9_gram275_run0 := by decide +kernel

private theorem box12133_9_gram275_run : box12133_9_gram274_left.bind (run row12133Orientation.signs 13 0xa15454835183531053a9539850989384a3919381438190818031) = box12133_9_gram275_run0 :=
  box12133_9_gram275_run0_eq

def box12133_9_gram275 : Tree 12 := .close 13 0xa15454835183531053a9539850989384a3919381438190818031
private theorem box12133_9_gram275_checked : box12133_9_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram274_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram275_run (by decide +kernel)

private def box12133_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram274_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_9_gram276_run0 : Option (Grid 12) := box12133_9_gram276_run0Rows.map Grid.ofRows
private theorem box12133_9_gram276_run0_eq : (box12133_9_gram274_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_9_gram276_run0 := by decide +kernel

private theorem box12133_9_gram276_run : box12133_9_gram274_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_9_gram276_run0 :=
  box12133_9_gram276_run0_eq

def box12133_9_gram276 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_9_gram276_checked : box12133_9_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram274_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram276_run (by decide +kernel)

def box12133_9_gram274 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (138800825332024) box12133_9_gram275 box12133_9_gram276
private theorem box12133_9_gram274_checked : box12133_9_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram268_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram274_run box12133_9_gram274_left_eq box12133_9_gram274_right_eq box12133_9_gram275_checked box12133_9_gram276_checked

def box12133_9_gram268 : Tree 12 := .split 4 0x90319381b4989184 1 10 (138420428953118) box12133_9_gram269 box12133_9_gram274
private theorem box12133_9_gram268_checked : box12133_9_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram267_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram268_run box12133_9_gram268_left_eq box12133_9_gram268_right_eq box12133_9_gram269_checked box12133_9_gram274_checked

private def box12133_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram267_right.bind (run row12133Orientation.signs 5 0xb580b184b084b4984081))).map Grid.toRows)
private def box12133_9_gram277_run0 : Option (Grid 12) := box12133_9_gram277_run0Rows.map Grid.ofRows
private theorem box12133_9_gram277_run0_eq : (box12133_9_gram267_right.bind (run row12133Orientation.signs 5 0xb580b184b084b4984081)) = box12133_9_gram277_run0 := by decide +kernel

private theorem box12133_9_gram277_run : box12133_9_gram267_right.bind (run row12133Orientation.signs 5 0xb580b184b084b4984081) = box12133_9_gram277_run0 :=
  box12133_9_gram277_run0_eq

private def box12133_9_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram277_run0 0 0 1 10 (138420428953118) false).map Grid.toRows)
private def box12133_9_gram277_left : Option (Grid 12) := box12133_9_gram277_leftRows.map Grid.ofRows
private theorem box12133_9_gram277_left_eq : splitChild? row12133Orientation.signs box12133_9_gram277_run0 0 0 1 10 (138420428953118) false = box12133_9_gram277_left := by decide +kernel

private def box12133_9_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram277_run0 0 0 1 10 (138420428953118) true).map Grid.toRows)
private def box12133_9_gram277_right : Option (Grid 12) := box12133_9_gram277_rightRows.map Grid.ofRows
private theorem box12133_9_gram277_right_eq : splitChild? row12133Orientation.signs box12133_9_gram277_run0 0 0 1 10 (138420428953118) true = box12133_9_gram277_right := by decide +kernel

private def box12133_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram277_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_9_gram278_run0 : Option (Grid 12) := box12133_9_gram278_run0Rows.map Grid.ofRows
private theorem box12133_9_gram278_run0_eq : (box12133_9_gram277_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_9_gram278_run0 := by decide +kernel

private theorem box12133_9_gram278_run : box12133_9_gram277_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_9_gram278_run0 :=
  box12133_9_gram278_run0_eq

private def box12133_9_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram278_run0 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram278_left : Option (Grid 12) := box12133_9_gram278_leftRows.map Grid.ofRows
private theorem box12133_9_gram278_left_eq : splitChild? row12133Orientation.signs box12133_9_gram278_run0 0 0 1 8 (140016987361936) false = box12133_9_gram278_left := by decide +kernel

private def box12133_9_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram278_run0 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram278_right : Option (Grid 12) := box12133_9_gram278_rightRows.map Grid.ofRows
private theorem box12133_9_gram278_right_eq : splitChild? row12133Orientation.signs box12133_9_gram278_run0 0 0 1 8 (140016987361936) true = box12133_9_gram278_right := by decide +kernel

private def box12133_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram278_left.bind (run row12133Orientation.signs 21 0xa072a2b172b1b2a1ba81a25151b8ba85b1a451a4a8b1b73154b8ba85b1a4b580ba85b0844081a8418031))).map Grid.toRows)
private def box12133_9_gram279_run0 : Option (Grid 12) := box12133_9_gram279_run0Rows.map Grid.ofRows
private theorem box12133_9_gram279_run0_eq : (box12133_9_gram278_left.bind (run row12133Orientation.signs 21 0xa072a2b172b1b2a1ba81a25151b8ba85b1a451a4a8b1b73154b8ba85b1a4b580ba85b0844081a8418031)) = box12133_9_gram279_run0 := by decide +kernel

private theorem box12133_9_gram279_run : box12133_9_gram278_left.bind (run row12133Orientation.signs 21 0xa072a2b172b1b2a1ba81a25151b8ba85b1a451a4a8b1b73154b8ba85b1a4b580ba85b0844081a8418031) = box12133_9_gram279_run0 :=
  box12133_9_gram279_run0_eq

def box12133_9_gram279 : Tree 12 := .close 21 0xa072a2b172b1b2a1ba81a25151b8ba85b1a451a4a8b1b73154b8ba85b1a4b580ba85b0844081a8418031
private theorem box12133_9_gram279_checked : box12133_9_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram278_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram279_run (by decide +kernel)

private def box12133_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram278_right.bind (run row12133Orientation.signs 19 0xa072a2b172b1b271ba41b731ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031))).map Grid.toRows)
private def box12133_9_gram280_run0 : Option (Grid 12) := box12133_9_gram280_run0Rows.map Grid.ofRows
private theorem box12133_9_gram280_run0_eq : (box12133_9_gram278_right.bind (run row12133Orientation.signs 19 0xa072a2b172b1b271ba41b731ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031)) = box12133_9_gram280_run0 := by decide +kernel

private theorem box12133_9_gram280_run : box12133_9_gram278_right.bind (run row12133Orientation.signs 19 0xa072a2b172b1b271ba41b731ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031) = box12133_9_gram280_run0 :=
  box12133_9_gram280_run0_eq

def box12133_9_gram280 : Tree 12 := .close 19 0xa072a2b172b1b271ba41b731ba85b1a4a8b1b581ba85b1a4b580b198ba859184b084a8418031
private theorem box12133_9_gram280_checked : box12133_9_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram278_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram280_run (by decide +kernel)

def box12133_9_gram278 : Tree 12 := .split 1 0xba84 1 8 (140016987361936) box12133_9_gram279 box12133_9_gram280
private theorem box12133_9_gram278_checked : box12133_9_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram277_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram278_run box12133_9_gram278_left_eq box12133_9_gram278_right_eq box12133_9_gram279_checked box12133_9_gram280_checked

private def box12133_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram277_right.bind (run row12133Orientation.signs 11 0x918551a454b8b581b1a45198ba8591a451a4ba84a841))).map Grid.toRows)
private def box12133_9_gram281_run0 : Option (Grid 12) := box12133_9_gram281_run0Rows.map Grid.ofRows
private theorem box12133_9_gram281_run0_eq : (box12133_9_gram277_right.bind (run row12133Orientation.signs 11 0x918551a454b8b581b1a45198ba8591a451a4ba84a841)) = box12133_9_gram281_run0 := by decide +kernel

private theorem box12133_9_gram281_run : box12133_9_gram277_right.bind (run row12133Orientation.signs 11 0x918551a454b8b581b1a45198ba8591a451a4ba84a841) = box12133_9_gram281_run0 :=
  box12133_9_gram281_run0_eq

def box12133_9_gram281 : Tree 12 := .close 11 0x918551a454b8b581b1a45198ba8591a451a4ba84a841
private theorem box12133_9_gram281_checked : box12133_9_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram277_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram281_run (by decide +kernel)

def box12133_9_gram277 : Tree 12 := .split 5 0xb580b184b084b4984081 1 10 (138420428953118) box12133_9_gram278 box12133_9_gram281
private theorem box12133_9_gram277_checked : box12133_9_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram267_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram277_run box12133_9_gram277_left_eq box12133_9_gram277_right_eq box12133_9_gram278_checked box12133_9_gram281_checked

def box12133_9_gram267 : Tree 12 := .split 1 0x8031 4 8 (61625195447456) box12133_9_gram268 box12133_9_gram277
private theorem box12133_9_gram267_checked : box12133_9_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram266_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram267_run box12133_9_gram267_left_eq box12133_9_gram267_right_eq box12133_9_gram268_checked box12133_9_gram277_checked

private def box12133_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram266_right.bind (run row12133Orientation.signs 2 0xa9419184))).map Grid.toRows)
private def box12133_9_gram282_run0 : Option (Grid 12) := box12133_9_gram282_run0Rows.map Grid.ofRows
private theorem box12133_9_gram282_run0_eq : (box12133_9_gram266_right.bind (run row12133Orientation.signs 2 0xa9419184)) = box12133_9_gram282_run0 := by decide +kernel

private theorem box12133_9_gram282_run : box12133_9_gram266_right.bind (run row12133Orientation.signs 2 0xa9419184) = box12133_9_gram282_run0 :=
  box12133_9_gram282_run0_eq

private def box12133_9_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram282_run0 0 0 4 8 (65426714899990) false).map Grid.toRows)
private def box12133_9_gram282_left : Option (Grid 12) := box12133_9_gram282_leftRows.map Grid.ofRows
private theorem box12133_9_gram282_left_eq : splitChild? row12133Orientation.signs box12133_9_gram282_run0 0 0 4 8 (65426714899990) false = box12133_9_gram282_left := by decide +kernel

private def box12133_9_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram282_run0 0 0 4 8 (65426714899990) true).map Grid.toRows)
private def box12133_9_gram282_right : Option (Grid 12) := box12133_9_gram282_rightRows.map Grid.ofRows
private theorem box12133_9_gram282_right_eq : splitChild? row12133Orientation.signs box12133_9_gram282_run0 0 0 4 8 (65426714899990) true = box12133_9_gram282_right := by decide +kernel

private def box12133_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram282_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_9_gram283_run0 : Option (Grid 12) := box12133_9_gram283_run0Rows.map Grid.ofRows
private theorem box12133_9_gram283_run0_eq : (box12133_9_gram282_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184)) = box12133_9_gram283_run0 := by decide +kernel

private theorem box12133_9_gram283_run : box12133_9_gram282_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184) = box12133_9_gram283_run0 :=
  box12133_9_gram283_run0_eq

def box12133_9_gram283 : Tree 12 := .close 8 0x51a4549151a95198a194a941a1949184
private theorem box12133_9_gram283_checked : box12133_9_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram282_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram283_run (by decide +kernel)

private def box12133_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram282_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184))).map Grid.toRows)
private def box12133_9_gram284_run0 : Option (Grid 12) := box12133_9_gram284_run0Rows.map Grid.ofRows
private theorem box12133_9_gram284_run0_eq : (box12133_9_gram282_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184)) = box12133_9_gram284_run0 := by decide +kernel

private theorem box12133_9_gram284_run : box12133_9_gram282_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184) = box12133_9_gram284_run0 :=
  box12133_9_gram284_run0_eq

private def box12133_9_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram284_run0 0 0 1 10 (138420428953118) false).map Grid.toRows)
private def box12133_9_gram284_left : Option (Grid 12) := box12133_9_gram284_leftRows.map Grid.ofRows
private theorem box12133_9_gram284_left_eq : splitChild? row12133Orientation.signs box12133_9_gram284_run0 0 0 1 10 (138420428953118) false = box12133_9_gram284_left := by decide +kernel

private def box12133_9_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram284_run0 0 0 1 10 (138420428953118) true).map Grid.toRows)
private def box12133_9_gram284_right : Option (Grid 12) := box12133_9_gram284_rightRows.map Grid.ofRows
private theorem box12133_9_gram284_right_eq : splitChild? row12133Orientation.signs box12133_9_gram284_run0 0 0 1 10 (138420428953118) true = box12133_9_gram284_right := by decide +kernel

private def box12133_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram284_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_9_gram285_run0 : Option (Grid 12) := box12133_9_gram285_run0Rows.map Grid.ofRows
private theorem box12133_9_gram285_run0_eq : (box12133_9_gram284_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_9_gram285_run0 := by decide +kernel

private theorem box12133_9_gram285_run : box12133_9_gram284_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_9_gram285_run0 :=
  box12133_9_gram285_run0_eq

private def box12133_9_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram285_run0 0 0 1 8 (184993823925872) false).map Grid.toRows)
private def box12133_9_gram285_left : Option (Grid 12) := box12133_9_gram285_leftRows.map Grid.ofRows
private theorem box12133_9_gram285_left_eq : splitChild? row12133Orientation.signs box12133_9_gram285_run0 0 0 1 8 (184993823925872) false = box12133_9_gram285_left := by decide +kernel

private def box12133_9_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram285_run0 0 0 1 8 (184993823925872) true).map Grid.toRows)
private def box12133_9_gram285_right : Option (Grid 12) := box12133_9_gram285_rightRows.map Grid.ofRows
private theorem box12133_9_gram285_right_eq : splitChild? row12133Orientation.signs box12133_9_gram285_run0 0 0 1 8 (184993823925872) true = box12133_9_gram285_right := by decide +kernel

private def box12133_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram285_left.bind (run row12133Orientation.signs 15 0x705275b172b1b7a1b271ba41b73151a991b851b8a1b4b1a4b198ba85a841))).map Grid.toRows)
private def box12133_9_gram286_run0 : Option (Grid 12) := box12133_9_gram286_run0Rows.map Grid.ofRows
private theorem box12133_9_gram286_run0_eq : (box12133_9_gram285_left.bind (run row12133Orientation.signs 15 0x705275b172b1b7a1b271ba41b73151a991b851b8a1b4b1a4b198ba85a841)) = box12133_9_gram286_run0 := by decide +kernel

private theorem box12133_9_gram286_run : box12133_9_gram285_left.bind (run row12133Orientation.signs 15 0x705275b172b1b7a1b271ba41b73151a991b851b8a1b4b1a4b198ba85a841) = box12133_9_gram286_run0 :=
  box12133_9_gram286_run0_eq

def box12133_9_gram286 : Tree 12 := .close 15 0x705275b172b1b7a1b271ba41b73151a991b851b8a1b4b1a4b198ba85a841
private theorem box12133_9_gram286_checked : box12133_9_gram286.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram285_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram286_run (by decide +kernel)

private def box12133_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram285_right.bind (run row12133Orientation.signs 12 0xb1a5b1a451a4519454b154a1b581ba71ba41b19851989184))).map Grid.toRows)
private def box12133_9_gram287_run0 : Option (Grid 12) := box12133_9_gram287_run0Rows.map Grid.ofRows
private theorem box12133_9_gram287_run0_eq : (box12133_9_gram285_right.bind (run row12133Orientation.signs 12 0xb1a5b1a451a4519454b154a1b581ba71ba41b19851989184)) = box12133_9_gram287_run0 := by decide +kernel

private theorem box12133_9_gram287_run : box12133_9_gram285_right.bind (run row12133Orientation.signs 12 0xb1a5b1a451a4519454b154a1b581ba71ba41b19851989184) = box12133_9_gram287_run0 :=
  box12133_9_gram287_run0_eq

def box12133_9_gram287 : Tree 12 := .close 12 0xb1a5b1a451a4519454b154a1b581ba71ba41b19851989184
private theorem box12133_9_gram287_checked : box12133_9_gram287.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram285_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram287_run (by decide +kernel)

def box12133_9_gram285 : Tree 12 := .split 1 0xa941 1 8 (184993823925872) box12133_9_gram286 box12133_9_gram287
private theorem box12133_9_gram285_checked : box12133_9_gram285.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram284_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram285_run box12133_9_gram285_left_eq box12133_9_gram285_right_eq box12133_9_gram286_checked box12133_9_gram287_checked

private def box12133_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram284_right.bind (run row12133Orientation.signs 8 0xa951a94191b851b8a1b4b1a451a4ba71))).map Grid.toRows)
private def box12133_9_gram288_run0 : Option (Grid 12) := box12133_9_gram288_run0Rows.map Grid.ofRows
private theorem box12133_9_gram288_run0_eq : (box12133_9_gram284_right.bind (run row12133Orientation.signs 8 0xa951a94191b851b8a1b4b1a451a4ba71)) = box12133_9_gram288_run0 := by decide +kernel

private theorem box12133_9_gram288_run : box12133_9_gram284_right.bind (run row12133Orientation.signs 8 0xa951a94191b851b8a1b4b1a451a4ba71) = box12133_9_gram288_run0 :=
  box12133_9_gram288_run0_eq

def box12133_9_gram288 : Tree 12 := .close 8 0xa951a94191b851b8a1b4b1a451a4ba71
private theorem box12133_9_gram288_checked : box12133_9_gram288.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram284_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram288_run (by decide +kernel)

def box12133_9_gram284 : Tree 12 := .split 8 0xb580b0844031ba9443b1b498b1989184 1 10 (138420428953118) box12133_9_gram285 box12133_9_gram288
private theorem box12133_9_gram284_checked : box12133_9_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram282_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram284_run box12133_9_gram284_left_eq box12133_9_gram284_right_eq box12133_9_gram285_checked box12133_9_gram288_checked

def box12133_9_gram282 : Tree 12 := .split 2 0xa9419184 4 8 (65426714899990) box12133_9_gram283 box12133_9_gram284
private theorem box12133_9_gram282_checked : box12133_9_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram266_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram282_run box12133_9_gram282_left_eq box12133_9_gram282_right_eq box12133_9_gram283_checked box12133_9_gram284_checked

def box12133_9_gram266 : Tree 12 := .split 0 0x0 1 8 (162505405643904) box12133_9_gram267 box12133_9_gram282
private theorem box12133_9_gram266_checked : box12133_9_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram265_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram266_run box12133_9_gram266_left_eq box12133_9_gram266_right_eq box12133_9_gram267_checked box12133_9_gram282_checked

private def box12133_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram265_right.bind (run row12133Orientation.signs 4 0x91a4a94191a4a941))).map Grid.toRows)
private def box12133_9_gram289_run0 : Option (Grid 12) := box12133_9_gram289_run0Rows.map Grid.ofRows
private theorem box12133_9_gram289_run0_eq : (box12133_9_gram265_right.bind (run row12133Orientation.signs 4 0x91a4a94191a4a941)) = box12133_9_gram289_run0 := by decide +kernel

private theorem box12133_9_gram289_run : box12133_9_gram265_right.bind (run row12133Orientation.signs 4 0x91a4a94191a4a941) = box12133_9_gram289_run0 :=
  box12133_9_gram289_run0_eq

private def box12133_9_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram289_run0 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram289_left : Option (Grid 12) := box12133_9_gram289_leftRows.map Grid.ofRows
private theorem box12133_9_gram289_left_eq : splitChild? row12133Orientation.signs box12133_9_gram289_run0 0 0 4 8 (61625195447456) false = box12133_9_gram289_left := by decide +kernel

private def box12133_9_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram289_run0 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram289_right : Option (Grid 12) := box12133_9_gram289_rightRows.map Grid.ofRows
private theorem box12133_9_gram289_right_eq : splitChild? row12133Orientation.signs box12133_9_gram289_run0 0 0 4 8 (61625195447456) true = box12133_9_gram289_right := by decide +kernel

private def box12133_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram289_left.bind (run row12133Orientation.signs 10 0xba93ba73a391ba819381a941b198a19481949184))).map Grid.toRows)
private def box12133_9_gram290_run0 : Option (Grid 12) := box12133_9_gram290_run0Rows.map Grid.ofRows
private theorem box12133_9_gram290_run0_eq : (box12133_9_gram289_left.bind (run row12133Orientation.signs 10 0xba93ba73a391ba819381a941b198a19481949184)) = box12133_9_gram290_run0 := by decide +kernel

private theorem box12133_9_gram290_run : box12133_9_gram289_left.bind (run row12133Orientation.signs 10 0xba93ba73a391ba819381a941b198a19481949184) = box12133_9_gram290_run0 :=
  box12133_9_gram290_run0_eq

def box12133_9_gram290 : Tree 12 := .close 10 0xba93ba73a391ba819381a941b198a19481949184
private theorem box12133_9_gram290_checked : box12133_9_gram290.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram289_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram290_run (by decide +kernel)

private def box12133_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram289_right.bind (run row12133Orientation.signs 19 0x51a45491918551a454b8b5815198b1a4ba948194ba71a94191a451a4b184a94154b8b4989184))).map Grid.toRows)
private def box12133_9_gram291_run0 : Option (Grid 12) := box12133_9_gram291_run0Rows.map Grid.ofRows
private theorem box12133_9_gram291_run0_eq : (box12133_9_gram289_right.bind (run row12133Orientation.signs 19 0x51a45491918551a454b8b5815198b1a4ba948194ba71a94191a451a4b184a94154b8b4989184)) = box12133_9_gram291_run0 := by decide +kernel

private theorem box12133_9_gram291_run : box12133_9_gram289_right.bind (run row12133Orientation.signs 19 0x51a45491918551a454b8b5815198b1a4ba948194ba71a94191a451a4b184a94154b8b4989184) = box12133_9_gram291_run0 :=
  box12133_9_gram291_run0_eq

def box12133_9_gram291 : Tree 12 := .close 19 0x51a45491918551a454b8b5815198b1a4ba948194ba71a94191a451a4b184a94154b8b4989184
private theorem box12133_9_gram291_checked : box12133_9_gram291.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram289_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram291_run (by decide +kernel)

def box12133_9_gram289 : Tree 12 := .split 4 0x91a4a94191a4a941 4 8 (61625195447456) box12133_9_gram290 box12133_9_gram291
private theorem box12133_9_gram289_checked : box12133_9_gram289.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram265_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram289_run box12133_9_gram289_left_eq box12133_9_gram289_right_eq box12133_9_gram290_checked box12133_9_gram291_checked

def box12133_9_gram265 : Tree 12 := .split 1 0x9184 1 10 (161441033371359) box12133_9_gram266 box12133_9_gram289
private theorem box12133_9_gram265_checked : box12133_9_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram264_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram265_run box12133_9_gram265_left_eq box12133_9_gram265_right_eq box12133_9_gram266_checked box12133_9_gram289_checked

private def box12133_9_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram264_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_9_gram292_run0 : Option (Grid 12) := box12133_9_gram292_run0Rows.map Grid.ofRows
private theorem box12133_9_gram292_run0_eq : (box12133_9_gram264_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_9_gram292_run0 := by decide +kernel

private theorem box12133_9_gram292_run : box12133_9_gram264_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_9_gram292_run0 :=
  box12133_9_gram292_run0_eq

def box12133_9_gram292 : Tree 12 := .close 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498
private theorem box12133_9_gram292_checked : box12133_9_gram292.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram292_run (by decide +kernel)

def box12133_9_gram264 : Tree 12 := .split 0 0x0 4 8 (99932984032999) box12133_9_gram265 box12133_9_gram292
theorem box12133_9_gram264_checked : box12133_9_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram222_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram264_run box12133_9_gram264_left_eq box12133_9_gram264_right_eq box12133_9_gram265_checked box12133_9_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
