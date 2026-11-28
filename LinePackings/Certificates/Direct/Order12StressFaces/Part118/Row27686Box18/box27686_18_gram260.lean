module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram260_run : box27686_18_gram259_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram259_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram259_left

private def box27686_18_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram259_left 0 0 3 7 (-7061931244108) false).map Grid.toRows)
private def box27686_18_gram260_left : Option (Grid 12) := box27686_18_gram260_leftRows.map Grid.ofRows
private theorem box27686_18_gram260_left_eq : splitChild? row27686Orientation.signs box27686_18_gram259_left 0 0 3 7 (-7061931244108) false = box27686_18_gram260_left := by decide +kernel

private def box27686_18_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram259_left 0 0 3 7 (-7061931244108) true).map Grid.toRows)
private def box27686_18_gram260_right : Option (Grid 12) := box27686_18_gram260_rightRows.map Grid.ofRows
private theorem box27686_18_gram260_right_eq : splitChild? row27686Orientation.signs box27686_18_gram259_left 0 0 3 7 (-7061931244108) true = box27686_18_gram260_right := by decide +kernel

private theorem box27686_18_gram261_run : box27686_18_gram260_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram260_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram260_left

private def box27686_18_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram260_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram261_left : Option (Grid 12) := box27686_18_gram261_leftRows.map Grid.ofRows
private theorem box27686_18_gram261_left_eq : splitChild? row27686Orientation.signs box27686_18_gram260_left 0 0 1 7 (-92309950884087) false = box27686_18_gram261_left := by decide +kernel

private def box27686_18_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram260_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram261_right : Option (Grid 12) := box27686_18_gram261_rightRows.map Grid.ofRows
private theorem box27686_18_gram261_right_eq : splitChild? row27686Orientation.signs box27686_18_gram260_left 0 0 1 7 (-92309950884087) true = box27686_18_gram261_right := by decide +kernel

private def box27686_18_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram261_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram262_run0 : Option (Grid 12) := box27686_18_gram262_run0Rows.map Grid.ofRows
private theorem box27686_18_gram262_run0_eq : (box27686_18_gram261_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram262_run0 := by decide +kernel

private theorem box27686_18_gram262_run : box27686_18_gram261_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram262_run0 :=
  box27686_18_gram262_run0_eq

private def box27686_18_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram262_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram262_left : Option (Grid 12) := box27686_18_gram262_leftRows.map Grid.ofRows
private theorem box27686_18_gram262_left_eq : splitChild? row27686Orientation.signs box27686_18_gram262_run0 0 0 1 10 (46314921535971) false = box27686_18_gram262_left := by decide +kernel

private def box27686_18_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram262_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram262_right : Option (Grid 12) := box27686_18_gram262_rightRows.map Grid.ofRows
private theorem box27686_18_gram262_right_eq : splitChild? row27686Orientation.signs box27686_18_gram262_run0 0 0 1 10 (46314921535971) true = box27686_18_gram262_right := by decide +kernel

private def box27686_18_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram262_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_18_gram263_run0 : Option (Grid 12) := box27686_18_gram263_run0Rows.map Grid.ofRows
private theorem box27686_18_gram263_run0_eq : (box27686_18_gram262_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371)) = box27686_18_gram263_run0 := by decide +kernel

private theorem box27686_18_gram263_run : box27686_18_gram262_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371) = box27686_18_gram263_run0 :=
  box27686_18_gram263_run0_eq

def box27686_18_gram263 : Tree 12 := .close 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371
private theorem box27686_18_gram263_checked : box27686_18_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram263_run (by decide +kernel)

private def box27686_18_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram262_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram264_run0 : Option (Grid 12) := box27686_18_gram264_run0Rows.map Grid.ofRows
private theorem box27686_18_gram264_run0_eq : (box27686_18_gram262_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_18_gram264_run0 := by decide +kernel

private theorem box27686_18_gram264_run : box27686_18_gram262_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_18_gram264_run0 :=
  box27686_18_gram264_run0_eq

def box27686_18_gram264 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_18_gram264_checked : box27686_18_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram262_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram264_run (by decide +kernel)

def box27686_18_gram262 : Tree 12 := .split 1 0x7031 1 10 (46314921535971) box27686_18_gram263 box27686_18_gram264
private theorem box27686_18_gram262_checked : box27686_18_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram261_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram262_run box27686_18_gram262_left_eq box27686_18_gram262_right_eq box27686_18_gram263_checked box27686_18_gram264_checked

private def box27686_18_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram261_right.bind (run row27686Orientation.signs 22 0x8174849387a14371718481748493984098109143437187a14381847184a781738073703287a187a3a471a371))).map Grid.toRows)
private def box27686_18_gram265_run0 : Option (Grid 12) := box27686_18_gram265_run0Rows.map Grid.ofRows
private theorem box27686_18_gram265_run0_eq : (box27686_18_gram261_right.bind (run row27686Orientation.signs 22 0x8174849387a14371718481748493984098109143437187a14381847184a781738073703287a187a3a471a371)) = box27686_18_gram265_run0 := by decide +kernel

private theorem box27686_18_gram265_run : box27686_18_gram261_right.bind (run row27686Orientation.signs 22 0x8174849387a14371718481748493984098109143437187a14381847184a781738073703287a187a3a471a371) = box27686_18_gram265_run0 :=
  box27686_18_gram265_run0_eq

def box27686_18_gram265 : Tree 12 := .close 22 0x8174849387a14371718481748493984098109143437187a14381847184a781738073703287a187a3a471a371
private theorem box27686_18_gram265_checked : box27686_18_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram261_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram265_run (by decide +kernel)

def box27686_18_gram261 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram262 box27686_18_gram265
private theorem box27686_18_gram261_checked : box27686_18_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram261_run box27686_18_gram261_left_eq box27686_18_gram261_right_eq box27686_18_gram262_checked box27686_18_gram265_checked

private theorem box27686_18_gram266_run : box27686_18_gram260_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram260_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram260_right

private def box27686_18_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram260_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram266_left : Option (Grid 12) := box27686_18_gram266_leftRows.map Grid.ofRows
private theorem box27686_18_gram266_left_eq : splitChild? row27686Orientation.signs box27686_18_gram260_right 0 0 1 7 (-92309950884087) false = box27686_18_gram266_left := by decide +kernel

private def box27686_18_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram260_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram266_right : Option (Grid 12) := box27686_18_gram266_rightRows.map Grid.ofRows
private theorem box27686_18_gram266_right_eq : splitChild? row27686Orientation.signs box27686_18_gram260_right 0 0 1 7 (-92309950884087) true = box27686_18_gram266_right := by decide +kernel

private def box27686_18_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram266_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_18_gram267_run0 : Option (Grid 12) := box27686_18_gram267_run0Rows.map Grid.ofRows
private theorem box27686_18_gram267_run0_eq : (box27686_18_gram266_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_18_gram267_run0 := by decide +kernel

private theorem box27686_18_gram267_run : box27686_18_gram266_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_18_gram267_run0 :=
  box27686_18_gram267_run0_eq

private def box27686_18_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram267_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram267_left : Option (Grid 12) := box27686_18_gram267_leftRows.map Grid.ofRows
private theorem box27686_18_gram267_left_eq : splitChild? row27686Orientation.signs box27686_18_gram267_run0 0 0 1 10 (46314921535971) false = box27686_18_gram267_left := by decide +kernel

private def box27686_18_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram267_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram267_right : Option (Grid 12) := box27686_18_gram267_rightRows.map Grid.ofRows
private theorem box27686_18_gram267_right_eq : splitChild? row27686Orientation.signs box27686_18_gram267_run0 0 0 1 10 (46314921535971) true = box27686_18_gram267_right := by decide +kernel

private def box27686_18_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram267_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_18_gram268_run0 : Option (Grid 12) := box27686_18_gram268_run0Rows.map Grid.ofRows
private theorem box27686_18_gram268_run0_eq : (box27686_18_gram267_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram268_run0 := by decide +kernel

private theorem box27686_18_gram268_run : box27686_18_gram267_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram268_run0 :=
  box27686_18_gram268_run0_eq

private def box27686_18_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram268_run0 0 0 3 7 (4846927394696) false).map Grid.toRows)
private def box27686_18_gram268_left : Option (Grid 12) := box27686_18_gram268_leftRows.map Grid.ofRows
private theorem box27686_18_gram268_left_eq : splitChild? row27686Orientation.signs box27686_18_gram268_run0 0 0 3 7 (4846927394696) false = box27686_18_gram268_left := by decide +kernel

private def box27686_18_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram268_run0 0 0 3 7 (4846927394696) true).map Grid.toRows)
private def box27686_18_gram268_right : Option (Grid 12) := box27686_18_gram268_rightRows.map Grid.ofRows
private theorem box27686_18_gram268_right_eq : splitChild? row27686Orientation.signs box27686_18_gram268_run0 0 0 3 7 (4846927394696) true = box27686_18_gram268_right := by decide +kernel

private def box27686_18_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram268_left.bind (run row27686Orientation.signs 13 0x90749783987387a19741918098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram269_run0 : Option (Grid 12) := box27686_18_gram269_run0Rows.map Grid.ofRows
private theorem box27686_18_gram269_run0_eq : (box27686_18_gram268_left.bind (run row27686Orientation.signs 13 0x90749783987387a19741918098308173807387a187a3a3717031)) = box27686_18_gram269_run0 := by decide +kernel

private theorem box27686_18_gram269_run : box27686_18_gram268_left.bind (run row27686Orientation.signs 13 0x90749783987387a19741918098308173807387a187a3a3717031) = box27686_18_gram269_run0 :=
  box27686_18_gram269_run0_eq

def box27686_18_gram269 : Tree 12 := .close 13 0x90749783987387a19741918098308173807387a187a3a3717031
private theorem box27686_18_gram269_checked : box27686_18_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram268_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram269_run (by decide +kernel)

private def box27686_18_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram268_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_18_gram270_run0 : Option (Grid 12) := box27686_18_gram270_run0Rows.map Grid.ofRows
private theorem box27686_18_gram270_run0_eq : (box27686_18_gram268_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_18_gram270_run0 := by decide +kernel

private theorem box27686_18_gram270_run : box27686_18_gram268_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_18_gram270_run0 :=
  box27686_18_gram270_run0_eq

def box27686_18_gram270 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_18_gram270_checked : box27686_18_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram268_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram270_run (by decide +kernel)

def box27686_18_gram268 : Tree 12 := .split 1 0xa471 3 7 (4846927394696) box27686_18_gram269 box27686_18_gram270
private theorem box27686_18_gram268_checked : box27686_18_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram267_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram268_run box27686_18_gram268_left_eq box27686_18_gram268_right_eq box27686_18_gram269_checked box27686_18_gram270_checked

private def box27686_18_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram267_right.bind (run row27686Orientation.signs 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram271_run0 : Option (Grid 12) := box27686_18_gram271_run0Rows.map Grid.ofRows
private theorem box27686_18_gram271_run0_eq : (box27686_18_gram267_right.bind (run row27686Orientation.signs 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_18_gram271_run0 := by decide +kernel

private theorem box27686_18_gram271_run : box27686_18_gram267_right.bind (run row27686Orientation.signs 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371) = box27686_18_gram271_run0 :=
  box27686_18_gram271_run0_eq

def box27686_18_gram271 : Tree 12 := .close 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_18_gram271_checked : box27686_18_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram271_run (by decide +kernel)

def box27686_18_gram267 : Tree 12 := .split 2 0x84717031 1 10 (46314921535971) box27686_18_gram268 box27686_18_gram271
private theorem box27686_18_gram267_checked : box27686_18_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram267_run box27686_18_gram267_left_eq box27686_18_gram267_right_eq box27686_18_gram268_checked box27686_18_gram271_checked

private def box27686_18_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram266_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_18_gram272_run0 : Option (Grid 12) := box27686_18_gram272_run0Rows.map Grid.ofRows
private theorem box27686_18_gram272_run0_eq : (box27686_18_gram266_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_18_gram272_run0 := by decide +kernel

private theorem box27686_18_gram272_run : box27686_18_gram266_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_18_gram272_run0 :=
  box27686_18_gram272_run0_eq

private def box27686_18_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram272_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram272_left : Option (Grid 12) := box27686_18_gram272_leftRows.map Grid.ofRows
private theorem box27686_18_gram272_left_eq : splitChild? row27686Orientation.signs box27686_18_gram272_run0 0 0 1 10 (46314921535971) false = box27686_18_gram272_left := by decide +kernel

private def box27686_18_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram272_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram272_right : Option (Grid 12) := box27686_18_gram272_rightRows.map Grid.ofRows
private theorem box27686_18_gram272_right_eq : splitChild? row27686Orientation.signs box27686_18_gram272_run0 0 0 1 10 (46314921535971) true = box27686_18_gram272_right := by decide +kernel

private def box27686_18_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram272_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_18_gram273_run0 : Option (Grid 12) := box27686_18_gram273_run0Rows.map Grid.ofRows
private theorem box27686_18_gram273_run0_eq : (box27686_18_gram272_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471)) = box27686_18_gram273_run0 := by decide +kernel

private theorem box27686_18_gram273_run : box27686_18_gram272_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471) = box27686_18_gram273_run0 :=
  box27686_18_gram273_run0_eq

def box27686_18_gram273 : Tree 12 := .close 12 0x981091749783807387a19840983084a78173807387a1a471
private theorem box27686_18_gram273_checked : box27686_18_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram272_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram273_run (by decide +kernel)

private def box27686_18_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram272_right.bind (run row27686Orientation.signs 16 0x9781987197318190918091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_18_gram274_run0 : Option (Grid 12) := box27686_18_gram274_run0Rows.map Grid.ofRows
private theorem box27686_18_gram274_run0_eq : (box27686_18_gram272_right.bind (run row27686Orientation.signs 16 0x9781987197318190918091749783807387a19840983084a78173807387a1a471)) = box27686_18_gram274_run0 := by decide +kernel

private theorem box27686_18_gram274_run : box27686_18_gram272_right.bind (run row27686Orientation.signs 16 0x9781987197318190918091749783807387a19840983084a78173807387a1a471) = box27686_18_gram274_run0 :=
  box27686_18_gram274_run0_eq

def box27686_18_gram274 : Tree 12 := .close 16 0x9781987197318190918091749783807387a19840983084a78173807387a1a471
private theorem box27686_18_gram274_checked : box27686_18_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram272_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram274_run (by decide +kernel)

def box27686_18_gram272 : Tree 12 := .split 2 0x84717031 1 10 (46314921535971) box27686_18_gram273 box27686_18_gram274
private theorem box27686_18_gram272_checked : box27686_18_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram266_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram272_run box27686_18_gram272_left_eq box27686_18_gram272_right_eq box27686_18_gram273_checked box27686_18_gram274_checked

def box27686_18_gram266 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram267 box27686_18_gram272
private theorem box27686_18_gram266_checked : box27686_18_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram260_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram266_run box27686_18_gram266_left_eq box27686_18_gram266_right_eq box27686_18_gram267_checked box27686_18_gram272_checked

def box27686_18_gram260 : Tree 12 := .split 0 0x0 3 7 (-7061931244108) box27686_18_gram261 box27686_18_gram266
theorem box27686_18_gram260_checked : box27686_18_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram259_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram260_run box27686_18_gram260_left_eq box27686_18_gram260_right_eq box27686_18_gram261_checked box27686_18_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
