module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram264_run : box27686_19_gram263_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram263_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram263_left

private def box27686_19_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram263_left 0 0 3 7 (-6617968113910) false).map Grid.toRows)
private def box27686_19_gram264_left : Option (Grid 12) := box27686_19_gram264_leftRows.map Grid.ofRows
private theorem box27686_19_gram264_left_eq : splitChild? row27686Orientation.signs box27686_19_gram263_left 0 0 3 7 (-6617968113910) false = box27686_19_gram264_left := by decide +kernel

private def box27686_19_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram263_left 0 0 3 7 (-6617968113910) true).map Grid.toRows)
private def box27686_19_gram264_right : Option (Grid 12) := box27686_19_gram264_rightRows.map Grid.ofRows
private theorem box27686_19_gram264_right_eq : splitChild? row27686Orientation.signs box27686_19_gram263_left 0 0 3 7 (-6617968113910) true = box27686_19_gram264_right := by decide +kernel

private theorem box27686_19_gram265_run : box27686_19_gram264_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram264_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram264_left

private def box27686_19_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram264_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram265_left : Option (Grid 12) := box27686_19_gram265_leftRows.map Grid.ofRows
private theorem box27686_19_gram265_left_eq : splitChild? row27686Orientation.signs box27686_19_gram264_left 0 0 1 7 (-92719166090921) false = box27686_19_gram265_left := by decide +kernel

private def box27686_19_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram264_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram265_right : Option (Grid 12) := box27686_19_gram265_rightRows.map Grid.ofRows
private theorem box27686_19_gram265_right_eq : splitChild? row27686Orientation.signs box27686_19_gram264_left 0 0 1 7 (-92719166090921) true = box27686_19_gram265_right := by decide +kernel

private def box27686_19_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram265_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram266_run0 : Option (Grid 12) := box27686_19_gram266_run0Rows.map Grid.ofRows
private theorem box27686_19_gram266_run0_eq : (box27686_19_gram265_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram266_run0 := by decide +kernel

private theorem box27686_19_gram266_run : box27686_19_gram265_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram266_run0 :=
  box27686_19_gram266_run0_eq

private def box27686_19_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram266_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram266_left : Option (Grid 12) := box27686_19_gram266_leftRows.map Grid.ofRows
private theorem box27686_19_gram266_left_eq : splitChild? row27686Orientation.signs box27686_19_gram266_run0 0 0 1 10 (46813935644152) false = box27686_19_gram266_left := by decide +kernel

private def box27686_19_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram266_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram266_right : Option (Grid 12) := box27686_19_gram266_rightRows.map Grid.ofRows
private theorem box27686_19_gram266_right_eq : splitChild? row27686Orientation.signs box27686_19_gram266_run0 0 0 1 10 (46813935644152) true = box27686_19_gram266_right := by decide +kernel

private def box27686_19_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram266_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_19_gram267_run0 : Option (Grid 12) := box27686_19_gram267_run0Rows.map Grid.ofRows
private theorem box27686_19_gram267_run0_eq : (box27686_19_gram266_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371)) = box27686_19_gram267_run0 := by decide +kernel

private theorem box27686_19_gram267_run : box27686_19_gram266_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371) = box27686_19_gram267_run0 :=
  box27686_19_gram267_run0_eq

def box27686_19_gram267 : Tree 12 := .close 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371
private theorem box27686_19_gram267_checked : box27686_19_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram267_run (by decide +kernel)

private def box27686_19_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram266_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram268_run0 : Option (Grid 12) := box27686_19_gram268_run0Rows.map Grid.ofRows
private theorem box27686_19_gram268_run0_eq : (box27686_19_gram266_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_19_gram268_run0 := by decide +kernel

private theorem box27686_19_gram268_run : box27686_19_gram266_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_19_gram268_run0 :=
  box27686_19_gram268_run0_eq

def box27686_19_gram268 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_19_gram268_checked : box27686_19_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram268_run (by decide +kernel)

def box27686_19_gram266 : Tree 12 := .split 1 0x7031 1 10 (46813935644152) box27686_19_gram267 box27686_19_gram268
private theorem box27686_19_gram266_checked : box27686_19_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram266_run box27686_19_gram266_left_eq box27686_19_gram266_right_eq box27686_19_gram267_checked box27686_19_gram268_checked

private def box27686_19_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram265_right.bind (run row27686Orientation.signs 23 0x8174849387a1437171848174849398409810914387a143718173807387a14381847184a7817387a187a3a471a371))).map Grid.toRows)
private def box27686_19_gram269_run0 : Option (Grid 12) := box27686_19_gram269_run0Rows.map Grid.ofRows
private theorem box27686_19_gram269_run0_eq : (box27686_19_gram265_right.bind (run row27686Orientation.signs 23 0x8174849387a1437171848174849398409810914387a143718173807387a14381847184a7817387a187a3a471a371)) = box27686_19_gram269_run0 := by decide +kernel

private theorem box27686_19_gram269_run : box27686_19_gram265_right.bind (run row27686Orientation.signs 23 0x8174849387a1437171848174849398409810914387a143718173807387a14381847184a7817387a187a3a471a371) = box27686_19_gram269_run0 :=
  box27686_19_gram269_run0_eq

def box27686_19_gram269 : Tree 12 := .close 23 0x8174849387a1437171848174849398409810914387a143718173807387a14381847184a7817387a187a3a471a371
private theorem box27686_19_gram269_checked : box27686_19_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram265_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram269_run (by decide +kernel)

def box27686_19_gram265 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram266 box27686_19_gram269
private theorem box27686_19_gram265_checked : box27686_19_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram264_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram265_run box27686_19_gram265_left_eq box27686_19_gram265_right_eq box27686_19_gram266_checked box27686_19_gram269_checked

private theorem box27686_19_gram270_run : box27686_19_gram264_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram264_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram264_right

private def box27686_19_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram264_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram270_left : Option (Grid 12) := box27686_19_gram270_leftRows.map Grid.ofRows
private theorem box27686_19_gram270_left_eq : splitChild? row27686Orientation.signs box27686_19_gram264_right 0 0 1 7 (-92719166090921) false = box27686_19_gram270_left := by decide +kernel

private def box27686_19_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram264_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram270_right : Option (Grid 12) := box27686_19_gram270_rightRows.map Grid.ofRows
private theorem box27686_19_gram270_right_eq : splitChild? row27686Orientation.signs box27686_19_gram264_right 0 0 1 7 (-92719166090921) true = box27686_19_gram270_right := by decide +kernel

private def box27686_19_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram270_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_19_gram271_run0 : Option (Grid 12) := box27686_19_gram271_run0Rows.map Grid.ofRows
private theorem box27686_19_gram271_run0_eq : (box27686_19_gram270_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_19_gram271_run0 := by decide +kernel

private theorem box27686_19_gram271_run : box27686_19_gram270_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_19_gram271_run0 :=
  box27686_19_gram271_run0_eq

private def box27686_19_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram271_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram271_left : Option (Grid 12) := box27686_19_gram271_leftRows.map Grid.ofRows
private theorem box27686_19_gram271_left_eq : splitChild? row27686Orientation.signs box27686_19_gram271_run0 0 0 1 10 (46813935644152) false = box27686_19_gram271_left := by decide +kernel

private def box27686_19_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram271_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram271_right : Option (Grid 12) := box27686_19_gram271_rightRows.map Grid.ofRows
private theorem box27686_19_gram271_right_eq : splitChild? row27686Orientation.signs box27686_19_gram271_run0 0 0 1 10 (46813935644152) true = box27686_19_gram271_right := by decide +kernel

private def box27686_19_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram271_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_19_gram272_run0 : Option (Grid 12) := box27686_19_gram272_run0Rows.map Grid.ofRows
private theorem box27686_19_gram272_run0_eq : (box27686_19_gram271_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram272_run0 := by decide +kernel

private theorem box27686_19_gram272_run : box27686_19_gram271_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram272_run0 :=
  box27686_19_gram272_run0_eq

private def box27686_19_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram272_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram272_left : Option (Grid 12) := box27686_19_gram272_leftRows.map Grid.ofRows
private theorem box27686_19_gram272_left_eq : splitChild? row27686Orientation.signs box27686_19_gram272_run0 0 0 3 7 (5276488015076) false = box27686_19_gram272_left := by decide +kernel

private def box27686_19_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram272_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram272_right : Option (Grid 12) := box27686_19_gram272_rightRows.map Grid.ofRows
private theorem box27686_19_gram272_right_eq : splitChild? row27686Orientation.signs box27686_19_gram272_run0 0 0 3 7 (5276488015076) true = box27686_19_gram272_right := by decide +kernel

private def box27686_19_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram272_left.bind (run row27686Orientation.signs 13 0x90749783987387a19741918098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_19_gram273_run0 : Option (Grid 12) := box27686_19_gram273_run0Rows.map Grid.ofRows
private theorem box27686_19_gram273_run0_eq : (box27686_19_gram272_left.bind (run row27686Orientation.signs 13 0x90749783987387a19741918098308173807387a187a3a3717031)) = box27686_19_gram273_run0 := by decide +kernel

private theorem box27686_19_gram273_run : box27686_19_gram272_left.bind (run row27686Orientation.signs 13 0x90749783987387a19741918098308173807387a187a3a3717031) = box27686_19_gram273_run0 :=
  box27686_19_gram273_run0_eq

def box27686_19_gram273 : Tree 12 := .close 13 0x90749783987387a19741918098308173807387a187a3a3717031
private theorem box27686_19_gram273_checked : box27686_19_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram272_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram273_run (by decide +kernel)

private def box27686_19_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram272_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_19_gram274_run0 : Option (Grid 12) := box27686_19_gram274_run0Rows.map Grid.ofRows
private theorem box27686_19_gram274_run0_eq : (box27686_19_gram272_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_19_gram274_run0 := by decide +kernel

private theorem box27686_19_gram274_run : box27686_19_gram272_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_19_gram274_run0 :=
  box27686_19_gram274_run0_eq

def box27686_19_gram274 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_19_gram274_checked : box27686_19_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram272_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram274_run (by decide +kernel)

def box27686_19_gram272 : Tree 12 := .split 1 0xa471 3 7 (5276488015076) box27686_19_gram273 box27686_19_gram274
private theorem box27686_19_gram272_checked : box27686_19_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram272_run box27686_19_gram272_left_eq box27686_19_gram272_right_eq box27686_19_gram273_checked box27686_19_gram274_checked

private def box27686_19_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram271_right.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram275_run0 : Option (Grid 12) := box27686_19_gram275_run0Rows.map Grid.ofRows
private theorem box27686_19_gram275_run0_eq : (box27686_19_gram271_right.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371)) = box27686_19_gram275_run0 := by decide +kernel

private theorem box27686_19_gram275_run : box27686_19_gram271_right.bind (run row27686Orientation.signs 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371) = box27686_19_gram275_run0 :=
  box27686_19_gram275_run0_eq

def box27686_19_gram275 : Tree 12 := .close 14 0x81748490984084a78493807387a14371437587a375a154a1a471a371
private theorem box27686_19_gram275_checked : box27686_19_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram275_run (by decide +kernel)

def box27686_19_gram271 : Tree 12 := .split 2 0x84717031 1 10 (46813935644152) box27686_19_gram272 box27686_19_gram275
private theorem box27686_19_gram271_checked : box27686_19_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram271_run box27686_19_gram271_left_eq box27686_19_gram271_right_eq box27686_19_gram272_checked box27686_19_gram275_checked

private def box27686_19_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram270_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031))).map Grid.toRows)
private def box27686_19_gram276_run0 : Option (Grid 12) := box27686_19_gram276_run0Rows.map Grid.ofRows
private theorem box27686_19_gram276_run0_eq : (box27686_19_gram270_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031)) = box27686_19_gram276_run0 := by decide +kernel

private theorem box27686_19_gram276_run : box27686_19_gram270_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031) = box27686_19_gram276_run0 :=
  box27686_19_gram276_run0_eq

private def box27686_19_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram276_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram276_left : Option (Grid 12) := box27686_19_gram276_leftRows.map Grid.ofRows
private theorem box27686_19_gram276_left_eq : splitChild? row27686Orientation.signs box27686_19_gram276_run0 0 0 1 10 (46813935644152) false = box27686_19_gram276_left := by decide +kernel

private def box27686_19_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram276_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram276_right : Option (Grid 12) := box27686_19_gram276_rightRows.map Grid.ofRows
private theorem box27686_19_gram276_right_eq : splitChild? row27686Orientation.signs box27686_19_gram276_run0 0 0 1 10 (46813935644152) true = box27686_19_gram276_right := by decide +kernel

private def box27686_19_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram276_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_19_gram277_run0 : Option (Grid 12) := box27686_19_gram277_run0Rows.map Grid.ofRows
private theorem box27686_19_gram277_run0_eq : (box27686_19_gram276_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471)) = box27686_19_gram277_run0 := by decide +kernel

private theorem box27686_19_gram277_run : box27686_19_gram276_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471) = box27686_19_gram277_run0 :=
  box27686_19_gram277_run0_eq

def box27686_19_gram277 : Tree 12 := .close 12 0x981091749783807387a19840983084a78173807387a1a471
private theorem box27686_19_gram277_checked : box27686_19_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram277_run (by decide +kernel)

private def box27686_19_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram276_right.bind (run row27686Orientation.signs 18 0x9781987197318190918091749783807387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_19_gram278_run0 : Option (Grid 12) := box27686_19_gram278_run0Rows.map Grid.ofRows
private theorem box27686_19_gram278_run0_eq : (box27686_19_gram276_right.bind (run row27686Orientation.signs 18 0x9781987197318190918091749783807387a1974191809840983084a78173807387a1a471)) = box27686_19_gram278_run0 := by decide +kernel

private theorem box27686_19_gram278_run : box27686_19_gram276_right.bind (run row27686Orientation.signs 18 0x9781987197318190918091749783807387a1974191809840983084a78173807387a1a471) = box27686_19_gram278_run0 :=
  box27686_19_gram278_run0_eq

def box27686_19_gram278 : Tree 12 := .close 18 0x9781987197318190918091749783807387a1974191809840983084a78173807387a1a471
private theorem box27686_19_gram278_checked : box27686_19_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram278_run (by decide +kernel)

def box27686_19_gram276 : Tree 12 := .split 4 0x87a38471a3717031 1 10 (46813935644152) box27686_19_gram277 box27686_19_gram278
private theorem box27686_19_gram276_checked : box27686_19_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram276_run box27686_19_gram276_left_eq box27686_19_gram276_right_eq box27686_19_gram277_checked box27686_19_gram278_checked

def box27686_19_gram270 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram271 box27686_19_gram276
private theorem box27686_19_gram270_checked : box27686_19_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram264_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram270_run box27686_19_gram270_left_eq box27686_19_gram270_right_eq box27686_19_gram271_checked box27686_19_gram276_checked

def box27686_19_gram264 : Tree 12 := .split 0 0x0 3 7 (-6617968113910) box27686_19_gram265 box27686_19_gram270
theorem box27686_19_gram264_checked : box27686_19_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram263_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram264_run box27686_19_gram264_left_eq box27686_19_gram264_right_eq box27686_19_gram265_checked box27686_19_gram270_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
