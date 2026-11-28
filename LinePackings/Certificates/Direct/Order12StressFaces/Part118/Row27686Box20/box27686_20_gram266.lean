module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram266_run : box27686_20_gram265_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram265_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram265_left

private def box27686_20_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram265_left 0 0 3 7 (-6172800511338) false).map Grid.toRows)
private def box27686_20_gram266_left : Option (Grid 12) := box27686_20_gram266_leftRows.map Grid.ofRows
private theorem box27686_20_gram266_left_eq : splitChild? row27686Orientation.signs box27686_20_gram265_left 0 0 3 7 (-6172800511338) false = box27686_20_gram266_left := by decide +kernel

private def box27686_20_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram265_left 0 0 3 7 (-6172800511338) true).map Grid.toRows)
private def box27686_20_gram266_right : Option (Grid 12) := box27686_20_gram266_rightRows.map Grid.ofRows
private theorem box27686_20_gram266_right_eq : splitChild? row27686Orientation.signs box27686_20_gram265_left 0 0 3 7 (-6172800511338) true = box27686_20_gram266_right := by decide +kernel

private theorem box27686_20_gram267_run : box27686_20_gram266_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram266_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram266_left

private def box27686_20_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram266_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram267_left : Option (Grid 12) := box27686_20_gram267_leftRows.map Grid.ofRows
private theorem box27686_20_gram267_left_eq : splitChild? row27686Orientation.signs box27686_20_gram266_left 0 0 1 7 (-93128684350647) false = box27686_20_gram267_left := by decide +kernel

private def box27686_20_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram266_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram267_right : Option (Grid 12) := box27686_20_gram267_rightRows.map Grid.ofRows
private theorem box27686_20_gram267_right_eq : splitChild? row27686Orientation.signs box27686_20_gram266_left 0 0 1 7 (-93128684350647) true = box27686_20_gram267_right := by decide +kernel

private def box27686_20_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram267_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram268_run0 : Option (Grid 12) := box27686_20_gram268_run0Rows.map Grid.ofRows
private theorem box27686_20_gram268_run0_eq : (box27686_20_gram267_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram268_run0 := by decide +kernel

private theorem box27686_20_gram268_run : box27686_20_gram267_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram268_run0 :=
  box27686_20_gram268_run0_eq

private def box27686_20_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram268_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram268_left : Option (Grid 12) := box27686_20_gram268_leftRows.map Grid.ofRows
private theorem box27686_20_gram268_left_eq : splitChild? row27686Orientation.signs box27686_20_gram268_run0 0 0 1 10 (47313374026382) false = box27686_20_gram268_left := by decide +kernel

private def box27686_20_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram268_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram268_right : Option (Grid 12) := box27686_20_gram268_rightRows.map Grid.ofRows
private theorem box27686_20_gram268_right_eq : splitChild? row27686Orientation.signs box27686_20_gram268_run0 0 0 1 10 (47313374026382) true = box27686_20_gram268_right := by decide +kernel

private def box27686_20_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram268_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_20_gram269_run0 : Option (Grid 12) := box27686_20_gram269_run0Rows.map Grid.ofRows
private theorem box27686_20_gram269_run0_eq : (box27686_20_gram268_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371)) = box27686_20_gram269_run0 := by decide +kernel

private theorem box27686_20_gram269_run : box27686_20_gram268_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371) = box27686_20_gram269_run0 :=
  box27686_20_gram269_run0_eq

def box27686_20_gram269 : Tree 12 := .close 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371
private theorem box27686_20_gram269_checked : box27686_20_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram269_run (by decide +kernel)

private def box27686_20_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram268_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram270_run0 : Option (Grid 12) := box27686_20_gram270_run0Rows.map Grid.ofRows
private theorem box27686_20_gram270_run0_eq : (box27686_20_gram268_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_20_gram270_run0 := by decide +kernel

private theorem box27686_20_gram270_run : box27686_20_gram268_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_20_gram270_run0 :=
  box27686_20_gram270_run0_eq

def box27686_20_gram270 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_20_gram270_checked : box27686_20_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram270_run (by decide +kernel)

def box27686_20_gram268 : Tree 12 := .split 1 0x7031 1 10 (47313374026382) box27686_20_gram269 box27686_20_gram270
private theorem box27686_20_gram268_checked : box27686_20_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram267_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram268_run box27686_20_gram268_left_eq box27686_20_gram268_right_eq box27686_20_gram269_checked box27686_20_gram270_checked

private def box27686_20_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram267_right.bind (run row27686Orientation.signs 23 0xa187817487a18741718481748493984098109143437187a14381847184a781738073703287a1327087a3a471a371))).map Grid.toRows)
private def box27686_20_gram271_run0 : Option (Grid 12) := box27686_20_gram271_run0Rows.map Grid.ofRows
private theorem box27686_20_gram271_run0_eq : (box27686_20_gram267_right.bind (run row27686Orientation.signs 23 0xa187817487a18741718481748493984098109143437187a14381847184a781738073703287a1327087a3a471a371)) = box27686_20_gram271_run0 := by decide +kernel

private theorem box27686_20_gram271_run : box27686_20_gram267_right.bind (run row27686Orientation.signs 23 0xa187817487a18741718481748493984098109143437187a14381847184a781738073703287a1327087a3a471a371) = box27686_20_gram271_run0 :=
  box27686_20_gram271_run0_eq

def box27686_20_gram271 : Tree 12 := .close 23 0xa187817487a18741718481748493984098109143437187a14381847184a781738073703287a1327087a3a471a371
private theorem box27686_20_gram271_checked : box27686_20_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram271_run (by decide +kernel)

def box27686_20_gram267 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram268 box27686_20_gram271
private theorem box27686_20_gram267_checked : box27686_20_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram267_run box27686_20_gram267_left_eq box27686_20_gram267_right_eq box27686_20_gram268_checked box27686_20_gram271_checked

private theorem box27686_20_gram272_run : box27686_20_gram266_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram266_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram266_right

private def box27686_20_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram266_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram272_left : Option (Grid 12) := box27686_20_gram272_leftRows.map Grid.ofRows
private theorem box27686_20_gram272_left_eq : splitChild? row27686Orientation.signs box27686_20_gram266_right 0 0 1 7 (-93128684350647) false = box27686_20_gram272_left := by decide +kernel

private def box27686_20_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram266_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram272_right : Option (Grid 12) := box27686_20_gram272_rightRows.map Grid.ofRows
private theorem box27686_20_gram272_right_eq : splitChild? row27686Orientation.signs box27686_20_gram266_right 0 0 1 7 (-93128684350647) true = box27686_20_gram272_right := by decide +kernel

private def box27686_20_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram272_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_20_gram273_run0 : Option (Grid 12) := box27686_20_gram273_run0Rows.map Grid.ofRows
private theorem box27686_20_gram273_run0_eq : (box27686_20_gram272_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_20_gram273_run0 := by decide +kernel

private theorem box27686_20_gram273_run : box27686_20_gram272_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_20_gram273_run0 :=
  box27686_20_gram273_run0_eq

private def box27686_20_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram273_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram273_left : Option (Grid 12) := box27686_20_gram273_leftRows.map Grid.ofRows
private theorem box27686_20_gram273_left_eq : splitChild? row27686Orientation.signs box27686_20_gram273_run0 0 0 1 10 (47313374026382) false = box27686_20_gram273_left := by decide +kernel

private def box27686_20_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram273_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram273_right : Option (Grid 12) := box27686_20_gram273_rightRows.map Grid.ofRows
private theorem box27686_20_gram273_right_eq : splitChild? row27686Orientation.signs box27686_20_gram273_run0 0 0 1 10 (47313374026382) true = box27686_20_gram273_right := by decide +kernel

private def box27686_20_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram273_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram274_run0 : Option (Grid 12) := box27686_20_gram274_run0Rows.map Grid.ofRows
private theorem box27686_20_gram274_run0_eq : (box27686_20_gram273_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram274_run0 := by decide +kernel

private theorem box27686_20_gram274_run : box27686_20_gram273_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram274_run0 :=
  box27686_20_gram274_run0_eq

private def box27686_20_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram274_run0 0 0 3 7 (5707186192698) false).map Grid.toRows)
private def box27686_20_gram274_left : Option (Grid 12) := box27686_20_gram274_leftRows.map Grid.ofRows
private theorem box27686_20_gram274_left_eq : splitChild? row27686Orientation.signs box27686_20_gram274_run0 0 0 3 7 (5707186192698) false = box27686_20_gram274_left := by decide +kernel

private def box27686_20_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram274_run0 0 0 3 7 (5707186192698) true).map Grid.toRows)
private def box27686_20_gram274_right : Option (Grid 12) := box27686_20_gram274_rightRows.map Grid.ofRows
private theorem box27686_20_gram274_right_eq : splitChild? row27686Orientation.signs box27686_20_gram274_run0 0 0 3 7 (5707186192698) true = box27686_20_gram274_right := by decide +kernel

private def box27686_20_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram274_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram275_run0 : Option (Grid 12) := box27686_20_gram275_run0Rows.map Grid.ofRows
private theorem box27686_20_gram275_run0_eq : (box27686_20_gram274_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031)) = box27686_20_gram275_run0 := by decide +kernel

private theorem box27686_20_gram275_run : box27686_20_gram274_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031) = box27686_20_gram275_run0 :=
  box27686_20_gram275_run0_eq

def box27686_20_gram275 : Tree 12 := .close 12 0x91749783917387a1978098308173807387a187a3a3717031
private theorem box27686_20_gram275_checked : box27686_20_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram274_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram275_run (by decide +kernel)

private def box27686_20_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram274_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_20_gram276_run0 : Option (Grid 12) := box27686_20_gram276_run0Rows.map Grid.ofRows
private theorem box27686_20_gram276_run0_eq : (box27686_20_gram274_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_20_gram276_run0 := by decide +kernel

private theorem box27686_20_gram276_run : box27686_20_gram274_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_20_gram276_run0 :=
  box27686_20_gram276_run0_eq

def box27686_20_gram276 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_20_gram276_checked : box27686_20_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram274_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram276_run (by decide +kernel)

def box27686_20_gram274 : Tree 12 := .split 1 0xa471 3 7 (5707186192698) box27686_20_gram275 box27686_20_gram276
private theorem box27686_20_gram274_checked : box27686_20_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram273_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram274_run box27686_20_gram274_left_eq box27686_20_gram274_right_eq box27686_20_gram275_checked box27686_20_gram276_checked

private def box27686_20_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram273_right.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram277_run0 : Option (Grid 12) := box27686_20_gram277_run0Rows.map Grid.ofRows
private theorem box27686_20_gram277_run0_eq : (box27686_20_gram273_right.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_20_gram277_run0 := by decide +kernel

private theorem box27686_20_gram277_run : box27686_20_gram273_right.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371) = box27686_20_gram277_run0 :=
  box27686_20_gram277_run0_eq

def box27686_20_gram277 : Tree 12 := .close 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_20_gram277_checked : box27686_20_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram277_run (by decide +kernel)

def box27686_20_gram273 : Tree 12 := .split 2 0x84717031 1 10 (47313374026382) box27686_20_gram274 box27686_20_gram277
private theorem box27686_20_gram273_checked : box27686_20_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram273_run box27686_20_gram273_left_eq box27686_20_gram273_right_eq box27686_20_gram274_checked box27686_20_gram277_checked

private def box27686_20_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram272_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031))).map Grid.toRows)
private def box27686_20_gram278_run0 : Option (Grid 12) := box27686_20_gram278_run0Rows.map Grid.ofRows
private theorem box27686_20_gram278_run0_eq : (box27686_20_gram272_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031)) = box27686_20_gram278_run0 := by decide +kernel

private theorem box27686_20_gram278_run : box27686_20_gram272_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031) = box27686_20_gram278_run0 :=
  box27686_20_gram278_run0_eq

private def box27686_20_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram278_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram278_left : Option (Grid 12) := box27686_20_gram278_leftRows.map Grid.ofRows
private theorem box27686_20_gram278_left_eq : splitChild? row27686Orientation.signs box27686_20_gram278_run0 0 0 1 10 (47313374026382) false = box27686_20_gram278_left := by decide +kernel

private def box27686_20_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram278_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram278_right : Option (Grid 12) := box27686_20_gram278_rightRows.map Grid.ofRows
private theorem box27686_20_gram278_right_eq : splitChild? row27686Orientation.signs box27686_20_gram278_run0 0 0 1 10 (47313374026382) true = box27686_20_gram278_right := by decide +kernel

private def box27686_20_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram278_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_20_gram279_run0 : Option (Grid 12) := box27686_20_gram279_run0Rows.map Grid.ofRows
private theorem box27686_20_gram279_run0_eq : (box27686_20_gram278_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471)) = box27686_20_gram279_run0 := by decide +kernel

private theorem box27686_20_gram279_run : box27686_20_gram278_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471) = box27686_20_gram279_run0 :=
  box27686_20_gram279_run0_eq

def box27686_20_gram279 : Tree 12 := .close 14 0x981091749783807387a1974191809840983084a78173807387a1a471
private theorem box27686_20_gram279_checked : box27686_20_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram278_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram279_run (by decide +kernel)

private def box27686_20_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram278_right.bind (run row27686Orientation.signs 17 0xa981a971973181909180981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_20_gram280_run0 : Option (Grid 12) := box27686_20_gram280_run0Rows.map Grid.ofRows
private theorem box27686_20_gram280_run0_eq : (box27686_20_gram278_right.bind (run row27686Orientation.signs 17 0xa981a971973181909180981091749783807387a19840983084a78173807387a1a471)) = box27686_20_gram280_run0 := by decide +kernel

private theorem box27686_20_gram280_run : box27686_20_gram278_right.bind (run row27686Orientation.signs 17 0xa981a971973181909180981091749783807387a19840983084a78173807387a1a471) = box27686_20_gram280_run0 :=
  box27686_20_gram280_run0_eq

def box27686_20_gram280 : Tree 12 := .close 17 0xa981a971973181909180981091749783807387a19840983084a78173807387a1a471
private theorem box27686_20_gram280_checked : box27686_20_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram280_run (by decide +kernel)

def box27686_20_gram278 : Tree 12 := .split 4 0x87a38471a3717031 1 10 (47313374026382) box27686_20_gram279 box27686_20_gram280
private theorem box27686_20_gram278_checked : box27686_20_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram278_run box27686_20_gram278_left_eq box27686_20_gram278_right_eq box27686_20_gram279_checked box27686_20_gram280_checked

def box27686_20_gram272 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram273 box27686_20_gram278
private theorem box27686_20_gram272_checked : box27686_20_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram272_run box27686_20_gram272_left_eq box27686_20_gram272_right_eq box27686_20_gram273_checked box27686_20_gram278_checked

def box27686_20_gram266 : Tree 12 := .split 0 0x0 3 7 (-6172800511338) box27686_20_gram267 box27686_20_gram272
theorem box27686_20_gram266_checked : box27686_20_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram266_run box27686_20_gram266_left_eq box27686_20_gram266_right_eq box27686_20_gram267_checked box27686_20_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
