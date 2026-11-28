module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box00.Bounds

/-! # Gram checks for row 30300 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram1_right.bind (run row30300Orientation.signs 1 0x5061))).map Grid.toRows)
private def box30300_0_gram35_run0 : Option (Grid 12) := box30300_0_gram35_run0Rows.map Grid.ofRows
private theorem box30300_0_gram35_run0_eq : (box30300_0_gram1_right.bind (run row30300Orientation.signs 1 0x5061)) = box30300_0_gram35_run0 := by decide +kernel

private theorem box30300_0_gram35_run : box30300_0_gram1_right.bind (run row30300Orientation.signs 1 0x5061) = box30300_0_gram35_run0 :=
  box30300_0_gram35_run0_eq

private def box30300_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram35_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box30300_0_gram35_left : Option (Grid 12) := box30300_0_gram35_leftRows.map Grid.ofRows
private theorem box30300_0_gram35_left_eq : splitChild? row30300Orientation.signs box30300_0_gram35_run0 0 0 4 5 (61246738316794) false = box30300_0_gram35_left := by decide +kernel

private def box30300_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram35_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box30300_0_gram35_right : Option (Grid 12) := box30300_0_gram35_rightRows.map Grid.ofRows
private theorem box30300_0_gram35_right_eq : splitChild? row30300Orientation.signs box30300_0_gram35_run0 0 0 4 5 (61246738316794) true = box30300_0_gram35_right := by decide +kernel

private def box30300_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram35_left.bind (run row30300Orientation.signs 24 0x9154605265915491b56196b8a195b1949864a9549654a2549154549191545491b496965491545491a941312021949154))).map Grid.toRows)
private def box30300_0_gram36_run0 : Option (Grid 12) := box30300_0_gram36_run0Rows.map Grid.ofRows
private theorem box30300_0_gram36_run0_eq : (box30300_0_gram35_left.bind (run row30300Orientation.signs 24 0x9154605265915491b56196b8a195b1949864a9549654a2549154549191545491b496965491545491a941312021949154)) = box30300_0_gram36_run0 := by decide +kernel

private theorem box30300_0_gram36_run : box30300_0_gram35_left.bind (run row30300Orientation.signs 24 0x9154605265915491b56196b8a195b1949864a9549654a2549154549191545491b496965491545491a941312021949154) = box30300_0_gram36_run0 :=
  box30300_0_gram36_run0_eq

private def box30300_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram36_run0 0 0 5 6 (138068017239947) false).map Grid.toRows)
private def box30300_0_gram36_left : Option (Grid 12) := box30300_0_gram36_leftRows.map Grid.ofRows
private theorem box30300_0_gram36_left_eq : splitChild? row30300Orientation.signs box30300_0_gram36_run0 0 0 5 6 (138068017239947) false = box30300_0_gram36_left := by decide +kernel

private def box30300_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram36_run0 0 0 5 6 (138068017239947) true).map Grid.toRows)
private def box30300_0_gram36_right : Option (Grid 12) := box30300_0_gram36_rightRows.map Grid.ofRows
private theorem box30300_0_gram36_right_eq : splitChild? row30300Orientation.signs box30300_0_gram36_run0 0 0 5 6 (138068017239947) true = box30300_0_gram36_right := by decide +kernel

private def box30300_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram36_left.bind (run row30300Orientation.signs 32 0x321031ba32a8a3b7b3a7a195b194ba54a954ba735491b561b361a361312032a8b3a7b4968296b1946184ba549654a2549154815421545491a3613160b4968196a195826561948564a95496549154a6525491))).map Grid.toRows)
private def box30300_0_gram37_run0 : Option (Grid 12) := box30300_0_gram37_run0Rows.map Grid.ofRows
private theorem box30300_0_gram37_run0_eq : (box30300_0_gram36_left.bind (run row30300Orientation.signs 32 0x321031ba32a8a3b7b3a7a195b194ba54a954ba735491b561b361a361312032a8b3a7b4968296b1946184ba549654a2549154815421545491a3613160b4968196a195826561948564a95496549154a6525491)) = box30300_0_gram37_run0 := by decide +kernel

private def box30300_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram37_run0.bind (run row30300Orientation.signs 9 0x321031ba32a8a3b7b3a7a195b194ba54a954))).map Grid.toRows)
private def box30300_0_gram37_run32 : Option (Grid 12) := box30300_0_gram37_run32Rows.map Grid.ofRows
private theorem box30300_0_gram37_run32_eq : (box30300_0_gram37_run0.bind (run row30300Orientation.signs 9 0x321031ba32a8a3b7b3a7a195b194ba54a954)) = box30300_0_gram37_run32 := by decide +kernel

private theorem box30300_0_gram37_run : box30300_0_gram36_left.bind (run row30300Orientation.signs 41 0x321031ba32a8a3b7b3a7a195b194ba54a954ba735491b561b361a361312032a8b3a7b4968296b1946184ba549654a2549154815421545491a3613160b4968196a195826561948564a95496549154a6525491) = box30300_0_gram37_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x321031ba32a8a3b7b3a7a195b194ba54a954ba735491b561b361a361312032a8b3a7b4968296b1946184ba549654a2549154815421545491a3613160b4968196a195826561948564a95496549154a6525491 box30300_0_gram37_run0_eq (box30300_0_gram37_run32_eq)

def box30300_0_gram37 : Tree 12 := .close 41 0x321031ba32a8a3b7b3a7a195b194ba54a954ba735491b561b361a361312032a8b3a7b4968296b1946184ba549654a2549154815421545491a3613160b4968196a195826561948564a95496549154a6525491
private theorem box30300_0_gram37_checked : box30300_0_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram37_run (by decide +kernel)

private def box30300_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram36_right.bind (run row30300Orientation.signs 30 0x9531532132909360312093b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba549654215453626052b561b361a3619061905132603160))).map Grid.toRows)
private def box30300_0_gram38_run0 : Option (Grid 12) := box30300_0_gram38_run0Rows.map Grid.ofRows
private theorem box30300_0_gram38_run0_eq : (box30300_0_gram36_right.bind (run row30300Orientation.signs 30 0x9531532132909360312093b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba549654215453626052b561b361a3619061905132603160)) = box30300_0_gram38_run0 := by decide +kernel

private theorem box30300_0_gram38_run : box30300_0_gram36_right.bind (run row30300Orientation.signs 30 0x9531532132909360312093b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba549654215453626052b561b361a3619061905132603160) = box30300_0_gram38_run0 :=
  box30300_0_gram38_run0_eq

def box30300_0_gram38 : Tree 12 := .close 30 0x9531532132909360312093b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba549654215453626052b561b361a3619061905132603160
private theorem box30300_0_gram38_checked : box30300_0_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram38_run (by decide +kernel)

def box30300_0_gram36 : Tree 12 := .split 24 0x9154605265915491b56196b8a195b1949864a9549654a2549154549191545491b496965491545491a941312021949154 5 6 (138068017239947) box30300_0_gram37 box30300_0_gram38
private theorem box30300_0_gram36_checked : box30300_0_gram36.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram36_run box30300_0_gram36_left_eq box30300_0_gram36_right_eq box30300_0_gram37_checked box30300_0_gram38_checked

private def box30300_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram35_right.bind (run row30300Orientation.signs 6 0xb194b4652194915460526542))).map Grid.toRows)
private def box30300_0_gram39_run0 : Option (Grid 12) := box30300_0_gram39_run0Rows.map Grid.ofRows
private theorem box30300_0_gram39_run0_eq : (box30300_0_gram35_right.bind (run row30300Orientation.signs 6 0xb194b4652194915460526542)) = box30300_0_gram39_run0 := by decide +kernel

private theorem box30300_0_gram39_run : box30300_0_gram35_right.bind (run row30300Orientation.signs 6 0xb194b4652194915460526542) = box30300_0_gram39_run0 :=
  box30300_0_gram39_run0_eq

private def box30300_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram39_run0 0 0 5 6 (142335343496625) false).map Grid.toRows)
private def box30300_0_gram39_left : Option (Grid 12) := box30300_0_gram39_leftRows.map Grid.ofRows
private theorem box30300_0_gram39_left_eq : splitChild? row30300Orientation.signs box30300_0_gram39_run0 0 0 5 6 (142335343496625) false = box30300_0_gram39_left := by decide +kernel

private def box30300_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram39_run0 0 0 5 6 (142335343496625) true).map Grid.toRows)
private def box30300_0_gram39_right : Option (Grid 12) := box30300_0_gram39_rightRows.map Grid.ofRows
private theorem box30300_0_gram39_right_eq : splitChild? row30300Orientation.signs box30300_0_gram39_run0 0 0 5 6 (142335343496625) true = box30300_0_gram39_right := by decide +kernel

private def box30300_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram39_left.bind (run row30300Orientation.signs 1 0xb165))).map Grid.toRows)
private def box30300_0_gram40_run0 : Option (Grid 12) := box30300_0_gram40_run0Rows.map Grid.ofRows
private theorem box30300_0_gram40_run0_eq : (box30300_0_gram39_left.bind (run row30300Orientation.signs 1 0xb165)) = box30300_0_gram40_run0 := by decide +kernel

private theorem box30300_0_gram40_run : box30300_0_gram39_left.bind (run row30300Orientation.signs 1 0xb165) = box30300_0_gram40_run0 :=
  box30300_0_gram40_run0_eq

private def box30300_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram40_run0 0 0 4 5 (85065168438236) false).map Grid.toRows)
private def box30300_0_gram40_left : Option (Grid 12) := box30300_0_gram40_leftRows.map Grid.ofRows
private theorem box30300_0_gram40_left_eq : splitChild? row30300Orientation.signs box30300_0_gram40_run0 0 0 4 5 (85065168438236) false = box30300_0_gram40_left := by decide +kernel

private def box30300_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram40_run0 0 0 4 5 (85065168438236) true).map Grid.toRows)
private def box30300_0_gram40_right : Option (Grid 12) := box30300_0_gram40_rightRows.map Grid.ofRows
private theorem box30300_0_gram40_right_eq : splitChild? row30300Orientation.signs box30300_0_gram40_run0 0 0 4 5 (85065168438236) true = box30300_0_gram40_right := by decide +kernel

private def box30300_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram40_left.bind (run row30300Orientation.signs 7 0xa942b361316031202194a2549154))).map Grid.toRows)
private def box30300_0_gram41_run0 : Option (Grid 12) := box30300_0_gram41_run0Rows.map Grid.ofRows
private theorem box30300_0_gram41_run0_eq : (box30300_0_gram40_left.bind (run row30300Orientation.signs 7 0xa942b361316031202194a2549154)) = box30300_0_gram41_run0 := by decide +kernel

private theorem box30300_0_gram41_run : box30300_0_gram40_left.bind (run row30300Orientation.signs 7 0xa942b361316031202194a2549154) = box30300_0_gram41_run0 :=
  box30300_0_gram41_run0_eq

private def box30300_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram41_run0 0 0 5 6 (123495659172804) false).map Grid.toRows)
private def box30300_0_gram41_left : Option (Grid 12) := box30300_0_gram41_leftRows.map Grid.ofRows
private theorem box30300_0_gram41_left_eq : splitChild? row30300Orientation.signs box30300_0_gram41_run0 0 0 5 6 (123495659172804) false = box30300_0_gram41_left := by decide +kernel

private def box30300_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram41_run0 0 0 5 6 (123495659172804) true).map Grid.toRows)
private def box30300_0_gram41_right : Option (Grid 12) := box30300_0_gram41_rightRows.map Grid.ofRows
private theorem box30300_0_gram41_right_eq : splitChild? row30300Orientation.signs box30300_0_gram41_run0 0 0 5 6 (123495659172804) true = box30300_0_gram41_right := by decide +kernel

private theorem box30300_0_gram42_run : box30300_0_gram41_left.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram41_left :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram41_left

private def box30300_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram41_left 0 0 4 5 (73155953377515) false).map Grid.toRows)
private def box30300_0_gram42_left : Option (Grid 12) := box30300_0_gram42_leftRows.map Grid.ofRows
private theorem box30300_0_gram42_left_eq : splitChild? row30300Orientation.signs box30300_0_gram41_left 0 0 4 5 (73155953377515) false = box30300_0_gram42_left := by decide +kernel

private def box30300_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram41_left 0 0 4 5 (73155953377515) true).map Grid.toRows)
private def box30300_0_gram42_right : Option (Grid 12) := box30300_0_gram42_rightRows.map Grid.ofRows
private theorem box30300_0_gram42_right_eq : splitChild? row30300Orientation.signs box30300_0_gram41_left 0 0 4 5 (73155953377515) true = box30300_0_gram42_right := by decide +kernel

private def box30300_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram42_left.bind (run row30300Orientation.signs 27 0x53a8a3b7538653626352b3613120321032653165536153989361316093b853a8ba546052b561b361a361506131602165856496546154))).map Grid.toRows)
private def box30300_0_gram43_run0 : Option (Grid 12) := box30300_0_gram43_run0Rows.map Grid.ofRows
private theorem box30300_0_gram43_run0_eq : (box30300_0_gram42_left.bind (run row30300Orientation.signs 27 0x53a8a3b7538653626352b3613120321032653165536153989361316093b853a8ba546052b561b361a361506131602165856496546154)) = box30300_0_gram43_run0 := by decide +kernel

private theorem box30300_0_gram43_run : box30300_0_gram42_left.bind (run row30300Orientation.signs 27 0x53a8a3b7538653626352b3613120321032653165536153989361316093b853a8ba546052b561b361a361506131602165856496546154) = box30300_0_gram43_run0 :=
  box30300_0_gram43_run0_eq

def box30300_0_gram43 : Tree 12 := .close 27 0x53a8a3b7538653626352b3613120321032653165536153989361316093b853a8ba546052b561b361a361506131602165856496546154
private theorem box30300_0_gram43_checked : box30300_0_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram43_run (by decide +kernel)

private def box30300_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram42_right.bind (run row30300Orientation.signs 4 0xa361a195a9549154))).map Grid.toRows)
private def box30300_0_gram44_run0 : Option (Grid 12) := box30300_0_gram44_run0Rows.map Grid.ofRows
private theorem box30300_0_gram44_run0_eq : (box30300_0_gram42_right.bind (run row30300Orientation.signs 4 0xa361a195a9549154)) = box30300_0_gram44_run0 := by decide +kernel

private theorem box30300_0_gram44_run : box30300_0_gram42_right.bind (run row30300Orientation.signs 4 0xa361a195a9549154) = box30300_0_gram44_run0 :=
  box30300_0_gram44_run0_eq

private def box30300_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram44_run0 0 0 5 6 (114075817010894) false).map Grid.toRows)
private def box30300_0_gram44_left : Option (Grid 12) := box30300_0_gram44_leftRows.map Grid.ofRows
private theorem box30300_0_gram44_left_eq : splitChild? row30300Orientation.signs box30300_0_gram44_run0 0 0 5 6 (114075817010894) false = box30300_0_gram44_left := by decide +kernel

private def box30300_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram44_run0 0 0 5 6 (114075817010894) true).map Grid.toRows)
private def box30300_0_gram44_right : Option (Grid 12) := box30300_0_gram44_rightRows.map Grid.ofRows
private theorem box30300_0_gram44_right_eq : splitChild? row30300Orientation.signs box30300_0_gram44_run0 0 0 5 6 (114075817010894) true = box30300_0_gram44_right := by decide +kernel

private def box30300_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram44_left.bind (run row30300Orientation.signs 16 0x532121303120321053a8a365326531655362321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_0_gram45_run0 : Option (Grid 12) := box30300_0_gram45_run0Rows.map Grid.ofRows
private theorem box30300_0_gram45_run0_eq : (box30300_0_gram44_left.bind (run row30300Orientation.signs 16 0x532121303120321053a8a365326531655362321053a831a6a685216585646154)) = box30300_0_gram45_run0 := by decide +kernel

private theorem box30300_0_gram45_run : box30300_0_gram44_left.bind (run row30300Orientation.signs 16 0x532121303120321053a8a365326531655362321053a831a6a685216585646154) = box30300_0_gram45_run0 :=
  box30300_0_gram45_run0_eq

def box30300_0_gram45 : Tree 12 := .close 16 0x532121303120321053a8a365326531655362321053a831a6a685216585646154
private theorem box30300_0_gram45_checked : box30300_0_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram45_run (by decide +kernel)

private def box30300_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram44_right.bind (run row30300Orientation.signs 29 0x4392ba61b361936153615341316053a832a8b194618481544392a3619361316096b893b8b29885b68196b465826598648564a654965460525061))).map Grid.toRows)
private def box30300_0_gram46_run0 : Option (Grid 12) := box30300_0_gram46_run0Rows.map Grid.ofRows
private theorem box30300_0_gram46_run0_eq : (box30300_0_gram44_right.bind (run row30300Orientation.signs 29 0x4392ba61b361936153615341316053a832a8b194618481544392a3619361316096b893b8b29885b68196b465826598648564a654965460525061)) = box30300_0_gram46_run0 := by decide +kernel

private theorem box30300_0_gram46_run : box30300_0_gram44_right.bind (run row30300Orientation.signs 29 0x4392ba61b361936153615341316053a832a8b194618481544392a3619361316096b893b8b29885b68196b465826598648564a654965460525061) = box30300_0_gram46_run0 :=
  box30300_0_gram46_run0_eq

private def box30300_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram46_run0 0 0 4 5 (79110560907875) false).map Grid.toRows)
private def box30300_0_gram46_left : Option (Grid 12) := box30300_0_gram46_leftRows.map Grid.ofRows
private theorem box30300_0_gram46_left_eq : splitChild? row30300Orientation.signs box30300_0_gram46_run0 0 0 4 5 (79110560907875) false = box30300_0_gram46_left := by decide +kernel

private def box30300_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram46_run0 0 0 4 5 (79110560907875) true).map Grid.toRows)
private def box30300_0_gram46_right : Option (Grid 12) := box30300_0_gram46_rightRows.map Grid.ofRows
private theorem box30300_0_gram46_right_eq : splitChild? row30300Orientation.signs box30300_0_gram46_run0 0 0 4 5 (79110560907875) true = box30300_0_gram46_right := by decide +kernel

private def box30300_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram46_left.bind (run row30300Orientation.signs 19 0x532121303120321053a832a8a3b731a6a195ba85a68582652165b5948564a954a25491546154))).map Grid.toRows)
private def box30300_0_gram47_run0 : Option (Grid 12) := box30300_0_gram47_run0Rows.map Grid.ofRows
private theorem box30300_0_gram47_run0_eq : (box30300_0_gram46_left.bind (run row30300Orientation.signs 19 0x532121303120321053a832a8a3b731a6a195ba85a68582652165b5948564a954a25491546154)) = box30300_0_gram47_run0 := by decide +kernel

private theorem box30300_0_gram47_run : box30300_0_gram46_left.bind (run row30300Orientation.signs 19 0x532121303120321053a832a8a3b731a6a195ba85a68582652165b5948564a954a25491546154) = box30300_0_gram47_run0 :=
  box30300_0_gram47_run0_eq

def box30300_0_gram47 : Tree 12 := .close 19 0x532121303120321053a832a8a3b731a6a195ba85a68582652165b5948564a954a25491546154
private theorem box30300_0_gram47_checked : box30300_0_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram47_run (by decide +kernel)

private def box30300_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram46_right.bind (run row30300Orientation.signs 32 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154a36193615341312075ba96b853a832a842b6a1954385b865b465b2658265b594618498648564a9549654915481542154))).map Grid.toRows)
private def box30300_0_gram48_run0 : Option (Grid 12) := box30300_0_gram48_run0Rows.map Grid.ofRows
private theorem box30300_0_gram48_run0_eq : (box30300_0_gram46_right.bind (run row30300Orientation.signs 32 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154a36193615341312075ba96b853a832a842b6a1954385b865b465b2658265b594618498648564a9549654915481542154)) = box30300_0_gram48_run0 := by decide +kernel

private def box30300_0_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram48_run0.bind (run row30300Orientation.signs 10 0x923121303120321032a83198a3b793b7b3a797b5))).map Grid.toRows)
private def box30300_0_gram48_run32 : Option (Grid 12) := box30300_0_gram48_run32Rows.map Grid.ofRows
private theorem box30300_0_gram48_run32_eq : (box30300_0_gram48_run0.bind (run row30300Orientation.signs 10 0x923121303120321032a83198a3b793b7b3a797b5)) = box30300_0_gram48_run32 := by decide +kernel

private theorem box30300_0_gram48_run : box30300_0_gram46_right.bind (run row30300Orientation.signs 42 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154a36193615341312075ba96b853a832a842b6a1954385b865b465b2658265b594618498648564a9549654915481542154) = box30300_0_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154a36193615341312075ba96b853a832a842b6a1954385b865b465b2658265b594618498648564a9549654915481542154 box30300_0_gram48_run0_eq (box30300_0_gram48_run32_eq)

def box30300_0_gram48 : Tree 12 := .close 42 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154a36193615341312075ba96b853a832a842b6a1954385b865b465b2658265b594618498648564a9549654915481542154
private theorem box30300_0_gram48_checked : box30300_0_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram48_run (by decide +kernel)

def box30300_0_gram46 : Tree 12 := .split 29 0x4392ba61b361936153615341316053a832a8b194618481544392a3619361316096b893b8b29885b68196b465826598648564a654965460525061 4 5 (79110560907875) box30300_0_gram47 box30300_0_gram48
private theorem box30300_0_gram46_checked : box30300_0_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram46_run box30300_0_gram46_left_eq box30300_0_gram46_right_eq box30300_0_gram47_checked box30300_0_gram48_checked

def box30300_0_gram44 : Tree 12 := .split 4 0xa361a195a9549154 5 6 (114075817010894) box30300_0_gram45 box30300_0_gram46
private theorem box30300_0_gram44_checked : box30300_0_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram44_run box30300_0_gram44_left_eq box30300_0_gram44_right_eq box30300_0_gram45_checked box30300_0_gram46_checked

def box30300_0_gram42 : Tree 12 := .split 0 0x0 4 5 (73155953377515) box30300_0_gram43 box30300_0_gram44
private theorem box30300_0_gram42_checked : box30300_0_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram42_run box30300_0_gram42_left_eq box30300_0_gram42_right_eq box30300_0_gram43_checked box30300_0_gram44_checked

private def box30300_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram41_right.bind (run row30300Orientation.signs 32 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361a361906190514051a631316080965063605250636052906190515063b561536096b853a85398b194a3619361316093b885b6b465986485649654506260525061))).map Grid.toRows)
private def box30300_0_gram49_run0 : Option (Grid 12) := box30300_0_gram49_run0Rows.map Grid.ofRows
private theorem box30300_0_gram49_run0_eq : (box30300_0_gram41_right.bind (run row30300Orientation.signs 32 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361a361906190514051a631316080965063605250636052906190515063b561536096b853a85398b194a3619361316093b885b6b465986485649654506260525061)) = box30300_0_gram49_run0 := by decide +kernel

private def box30300_0_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram49_run0.bind (run row30300Orientation.signs 27 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361))).map Grid.toRows)
private def box30300_0_gram49_run32 : Option (Grid 12) := box30300_0_gram49_run32Rows.map Grid.ofRows
private theorem box30300_0_gram49_run32_eq : (box30300_0_gram49_run0.bind (run row30300Orientation.signs 27 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361)) = box30300_0_gram49_run32 := by decide +kernel

private theorem box30300_0_gram49_run : box30300_0_gram41_right.bind (run row30300Orientation.signs 59 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361a361906190514051a631316080965063605250636052906190515063b561536096b853a85398b194a3619361316093b885b6b465986485649654506260525061) = box30300_0_gram49_run32 :=
  run_from_eq row30300Orientation.signs 32 27 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361a361906190514051a631316080965063605250636052906190515063b561536096b853a85398b194a3619361316093b885b6b465986485649654506260525061 box30300_0_gram49_run0_eq (box30300_0_gram49_run32_eq)

def box30300_0_gram49 : Tree 12 := .close 59 0x63b7769363909760936093b7b3a7709676a5a3547083906360525341a63197603160431093b7b3a7809697b576a5708350636052b361a361906190514051a631316080965063605250636052906190515063b561536096b853a85398b194a3619361316093b885b6b465986485649654506260525061
private theorem box30300_0_gram49_checked : box30300_0_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram49_run (by decide +kernel)

def box30300_0_gram41 : Tree 12 := .split 7 0xa942b361316031202194a2549154 5 6 (123495659172804) box30300_0_gram42 box30300_0_gram49
private theorem box30300_0_gram41_checked : box30300_0_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram41_run box30300_0_gram41_left_eq box30300_0_gram41_right_eq box30300_0_gram42_checked box30300_0_gram49_checked

private def box30300_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram40_right.bind (run row30300Orientation.signs 9 0x93b8b361a94131603120b465a65491542154))).map Grid.toRows)
private def box30300_0_gram50_run0 : Option (Grid 12) := box30300_0_gram50_run0Rows.map Grid.ofRows
private theorem box30300_0_gram50_run0_eq : (box30300_0_gram40_right.bind (run row30300Orientation.signs 9 0x93b8b361a94131603120b465a65491542154)) = box30300_0_gram50_run0 := by decide +kernel

private theorem box30300_0_gram50_run : box30300_0_gram40_right.bind (run row30300Orientation.signs 9 0x93b8b361a94131603120b465a65491542154) = box30300_0_gram50_run0 :=
  box30300_0_gram50_run0_eq

private def box30300_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram50_run0 0 0 5 6 (123495659172804) false).map Grid.toRows)
private def box30300_0_gram50_left : Option (Grid 12) := box30300_0_gram50_leftRows.map Grid.ofRows
private theorem box30300_0_gram50_left_eq : splitChild? row30300Orientation.signs box30300_0_gram50_run0 0 0 5 6 (123495659172804) false = box30300_0_gram50_left := by decide +kernel

private def box30300_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram50_run0 0 0 5 6 (123495659172804) true).map Grid.toRows)
private def box30300_0_gram50_right : Option (Grid 12) := box30300_0_gram50_rightRows.map Grid.ofRows
private theorem box30300_0_gram50_right_eq : splitChild? row30300Orientation.signs box30300_0_gram50_run0 0 0 5 6 (123495659172804) true = box30300_0_gram50_right := by decide +kernel

private theorem box30300_0_gram51_run : box30300_0_gram50_left.bind (run row30300Orientation.signs 0 0x0) = box30300_0_gram50_left :=
  run_from_zero row30300Orientation.signs 0 box30300_0_gram50_left

private def box30300_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram50_left 0 0 4 5 (96974383498957) false).map Grid.toRows)
private def box30300_0_gram51_left : Option (Grid 12) := box30300_0_gram51_leftRows.map Grid.ofRows
private theorem box30300_0_gram51_left_eq : splitChild? row30300Orientation.signs box30300_0_gram50_left 0 0 4 5 (96974383498957) false = box30300_0_gram51_left := by decide +kernel

private def box30300_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram50_left 0 0 4 5 (96974383498957) true).map Grid.toRows)
private def box30300_0_gram51_right : Option (Grid 12) := box30300_0_gram51_rightRows.map Grid.ofRows
private theorem box30300_0_gram51_right_eq : splitChild? row30300Orientation.signs box30300_0_gram50_left 0 0 4 5 (96974383498957) true = box30300_0_gram51_right := by decide +kernel

private def box30300_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram51_left.bind (run row30300Orientation.signs 17 0x63a8a361326031606052a6b1506161848196a195b594b194a9549654915481542154))).map Grid.toRows)
private def box30300_0_gram52_run0 : Option (Grid 12) := box30300_0_gram52_run0Rows.map Grid.ofRows
private theorem box30300_0_gram52_run0_eq : (box30300_0_gram51_left.bind (run row30300Orientation.signs 17 0x63a8a361326031606052a6b1506161848196a195b594b194a9549654915481542154)) = box30300_0_gram52_run0 := by decide +kernel

private theorem box30300_0_gram52_run : box30300_0_gram51_left.bind (run row30300Orientation.signs 17 0x63a8a361326031606052a6b1506161848196a195b594b194a9549654915481542154) = box30300_0_gram52_run0 :=
  box30300_0_gram52_run0_eq

private def box30300_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram52_run0 0 0 5 6 (114075817010894) false).map Grid.toRows)
private def box30300_0_gram52_left : Option (Grid 12) := box30300_0_gram52_leftRows.map Grid.ofRows
private theorem box30300_0_gram52_left_eq : splitChild? row30300Orientation.signs box30300_0_gram52_run0 0 0 5 6 (114075817010894) false = box30300_0_gram52_left := by decide +kernel

private def box30300_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram52_run0 0 0 5 6 (114075817010894) true).map Grid.toRows)
private def box30300_0_gram52_right : Option (Grid 12) := box30300_0_gram52_rightRows.map Grid.ofRows
private theorem box30300_0_gram52_right_eq : splitChild? row30300Orientation.signs box30300_0_gram52_run0 0 0 5 6 (114075817010894) true = box30300_0_gram52_right := by decide +kernel

private def box30300_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram52_left.bind (run row30300Orientation.signs 13 0xa3619361316075ba63a86052ba61a36150613160618481548564))).map Grid.toRows)
private def box30300_0_gram53_run0 : Option (Grid 12) := box30300_0_gram53_run0Rows.map Grid.ofRows
private theorem box30300_0_gram53_run0_eq : (box30300_0_gram52_left.bind (run row30300Orientation.signs 13 0xa3619361316075ba63a86052ba61a36150613160618481548564)) = box30300_0_gram53_run0 := by decide +kernel

private theorem box30300_0_gram53_run : box30300_0_gram52_left.bind (run row30300Orientation.signs 13 0xa3619361316075ba63a86052ba61a36150613160618481548564) = box30300_0_gram53_run0 :=
  box30300_0_gram53_run0_eq

private def box30300_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram53_run0 0 0 4 5 (91019775968596) false).map Grid.toRows)
private def box30300_0_gram53_left : Option (Grid 12) := box30300_0_gram53_leftRows.map Grid.ofRows
private theorem box30300_0_gram53_left_eq : splitChild? row30300Orientation.signs box30300_0_gram53_run0 0 0 4 5 (91019775968596) false = box30300_0_gram53_left := by decide +kernel

private def box30300_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_0_gram53_run0 0 0 4 5 (91019775968596) true).map Grid.toRows)
private def box30300_0_gram53_right : Option (Grid 12) := box30300_0_gram53_rightRows.map Grid.ofRows
private theorem box30300_0_gram53_right_eq : splitChild? row30300Orientation.signs box30300_0_gram53_run0 0 0 4 5 (91019775968596) true = box30300_0_gram53_right := by decide +kernel

private def box30300_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram53_left.bind (run row30300Orientation.signs 29 0x93515341312053a8a3b793b7b3a797b5b3854385326531654392a36193615361316075ba63a853a85398a195a6852165b5948564a95491546154))).map Grid.toRows)
private def box30300_0_gram54_run0 : Option (Grid 12) := box30300_0_gram54_run0Rows.map Grid.ofRows
private theorem box30300_0_gram54_run0_eq : (box30300_0_gram53_left.bind (run row30300Orientation.signs 29 0x93515341312053a8a3b793b7b3a797b5b3854385326531654392a36193615361316075ba63a853a85398a195a6852165b5948564a95491546154)) = box30300_0_gram54_run0 := by decide +kernel

private theorem box30300_0_gram54_run : box30300_0_gram53_left.bind (run row30300Orientation.signs 29 0x93515341312053a8a3b793b7b3a797b5b3854385326531654392a36193615361316075ba63a853a85398a195a6852165b5948564a95491546154) = box30300_0_gram54_run0 :=
  box30300_0_gram54_run0_eq

def box30300_0_gram54 : Tree 12 := .close 29 0x93515341312053a8a3b793b7b3a797b5b3854385326531654392a36193615361316075ba63a853a85398a195a6852165b5948564a95491546154
private theorem box30300_0_gram54_checked : box30300_0_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram53_left = true :=
  Tree.checkToFrom_close_eq box30300_0_gram54_run (by decide +kernel)

private def box30300_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram53_right.bind (run row30300Orientation.signs 32 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b571a5a2652165b594b194618481549063a6b176a1b361a36190619051316075ba63a893a797b571a5a195b4658265b594b19461848564a954a654965491548154))).map Grid.toRows)
private def box30300_0_gram55_run0 : Option (Grid 12) := box30300_0_gram55_run0Rows.map Grid.ofRows
private theorem box30300_0_gram55_run0_eq : (box30300_0_gram53_right.bind (run row30300Orientation.signs 32 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b571a5a2652165b594b194618481549063a6b176a1b361a36190619051316075ba63a893a797b571a5a195b4658265b594b19461848564a954a654965491548154)) = box30300_0_gram55_run0 := by decide +kernel

private def box30300_0_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram55_run0.bind (run row30300Orientation.signs 17 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b5))).map Grid.toRows)
private def box30300_0_gram55_run32 : Option (Grid 12) := box30300_0_gram55_run32Rows.map Grid.ofRows
private theorem box30300_0_gram55_run32_eq : (box30300_0_gram55_run0.bind (run row30300Orientation.signs 17 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b5)) = box30300_0_gram55_run32 := by decide +kernel

private theorem box30300_0_gram55_run : box30300_0_gram53_right.bind (run row30300Orientation.signs 49 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b571a5a2652165b594b194618481549063a6b176a1b361a36190619051316075ba63a893a797b571a5a195b4658265b594b19461848564a954a654965491548154) = box30300_0_gram55_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b571a5a2652165b594b194618481549063a6b176a1b361a36190619051316075ba63a893a797b571a5a195b4658265b594b19461848564a954a654965491548154 box30300_0_gram55_run0_eq (box30300_0_gram55_run32_eq)

def box30300_0_gram55 : Tree 12 := .close 49 0x31a771b671967693976376b1976193617130312063a832a893b7b3a73196709697b571a5a2652165b594b194618481549063a6b176a1b361a36190619051316075ba63a893a797b571a5a195b4658265b594b19461848564a954a654965491548154
private theorem box30300_0_gram55_checked : box30300_0_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram55_run (by decide +kernel)

def box30300_0_gram53 : Tree 12 := .split 13 0xa3619361316075ba63a86052ba61a36150613160618481548564 4 5 (91019775968596) box30300_0_gram54 box30300_0_gram55
private theorem box30300_0_gram53_checked : box30300_0_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram53_run box30300_0_gram53_left_eq box30300_0_gram53_right_eq box30300_0_gram54_checked box30300_0_gram55_checked

private def box30300_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram52_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b531b5b38582652165b594b1946184b86498648154b361a3619361312075ba96b863a853a832a885b6ba65b865b465a2658265b16521659864b5648564a65496545362))).map Grid.toRows)
private def box30300_0_gram56_run0 : Option (Grid 12) := box30300_0_gram56_run0Rows.map Grid.ofRows
private theorem box30300_0_gram56_run0_eq : (box30300_0_gram52_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b531b5b38582652165b594b1946184b86498648154b361a3619361312075ba96b863a853a832a885b6ba65b865b465a2658265b16521659864b5648564a65496545362)) = box30300_0_gram56_run0 := by decide +kernel

private def box30300_0_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram56_run0.bind (run row30300Orientation.signs 7 0x32103298319893b7b3a797b531b5))).map Grid.toRows)
private def box30300_0_gram56_run32 : Option (Grid 12) := box30300_0_gram56_run32Rows.map Grid.ofRows
private theorem box30300_0_gram56_run32_eq : (box30300_0_gram56_run0.bind (run row30300Orientation.signs 7 0x32103298319893b7b3a797b531b5)) = box30300_0_gram56_run32 := by decide +kernel

private theorem box30300_0_gram56_run : box30300_0_gram52_right.bind (run row30300Orientation.signs 39 0x32103298319893b7b3a797b531b5b38582652165b594b1946184b86498648154b361a3619361312075ba96b863a853a832a885b6ba65b865b465a2658265b16521659864b5648564a65496545362) = box30300_0_gram56_run32 :=
  run_from_eq row30300Orientation.signs 32 7 0x32103298319893b7b3a797b531b5b38582652165b594b1946184b86498648154b361a3619361312075ba96b863a853a832a885b6ba65b865b465a2658265b16521659864b5648564a65496545362 box30300_0_gram56_run0_eq (box30300_0_gram56_run32_eq)

def box30300_0_gram56 : Tree 12 := .close 39 0x32103298319893b7b3a797b531b5b38582652165b594b1946184b86498648154b361a3619361312075ba96b863a853a832a885b6ba65b865b465a2658265b16521659864b5648564a65496545362
private theorem box30300_0_gram56_checked : box30300_0_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram56_run (by decide +kernel)

def box30300_0_gram52 : Tree 12 := .split 17 0x63a8a361326031606052a6b1506161848196a195b594b194a9549654915481542154 5 6 (114075817010894) box30300_0_gram53 box30300_0_gram56
private theorem box30300_0_gram52_checked : box30300_0_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram51_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram52_run box30300_0_gram52_left_eq box30300_0_gram52_right_eq box30300_0_gram53_checked box30300_0_gram56_checked

private def box30300_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram51_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7319697b5928575a49864ba61b361a3619361316075ba96b863a893a797b5a1952165b594b1946184b86498648154a6b1a361a941a1958195b46574658265b1948564a954a65496549154))).map Grid.toRows)
private def box30300_0_gram57_run0 : Option (Grid 12) := box30300_0_gram57_run0Rows.map Grid.ofRows
private theorem box30300_0_gram57_run0_eq : (box30300_0_gram51_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7319697b5928575a49864ba61b361a3619361316075ba96b863a893a797b5a1952165b594b1946184b86498648154a6b1a361a941a1958195b46574658265b1948564a954a65496549154)) = box30300_0_gram57_run0 := by decide +kernel

private def box30300_0_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram57_run0.bind (run row30300Orientation.signs 10 0x32103298319893b7b3a7319697b5928575a49864))).map Grid.toRows)
private def box30300_0_gram57_run32 : Option (Grid 12) := box30300_0_gram57_run32Rows.map Grid.ofRows
private theorem box30300_0_gram57_run32_eq : (box30300_0_gram57_run0.bind (run row30300Orientation.signs 10 0x32103298319893b7b3a7319697b5928575a49864)) = box30300_0_gram57_run32 := by decide +kernel

private theorem box30300_0_gram57_run : box30300_0_gram51_right.bind (run row30300Orientation.signs 42 0x32103298319893b7b3a7319697b5928575a49864ba61b361a3619361316075ba96b863a893a797b5a1952165b594b1946184b86498648154a6b1a361a941a1958195b46574658265b1948564a954a65496549154) = box30300_0_gram57_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x32103298319893b7b3a7319697b5928575a49864ba61b361a3619361316075ba96b863a893a797b5a1952165b594b1946184b86498648154a6b1a361a941a1958195b46574658265b1948564a954a65496549154 box30300_0_gram57_run0_eq (box30300_0_gram57_run32_eq)

def box30300_0_gram57 : Tree 12 := .close 42 0x32103298319893b7b3a7319697b5928575a49864ba61b361a3619361316075ba96b863a893a797b5a1952165b594b1946184b86498648154a6b1a361a941a1958195b46574658265b1948564a954a65496549154
private theorem box30300_0_gram57_checked : box30300_0_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram57_run (by decide +kernel)

def box30300_0_gram51 : Tree 12 := .split 0 0x0 4 5 (96974383498957) box30300_0_gram52 box30300_0_gram57
private theorem box30300_0_gram51_checked : box30300_0_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram50_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram51_run box30300_0_gram51_left_eq box30300_0_gram51_right_eq box30300_0_gram52_checked box30300_0_gram57_checked

private def box30300_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram50_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_0_gram58_run0 : Option (Grid 12) := box30300_0_gram58_run0Rows.map Grid.ofRows
private theorem box30300_0_gram58_run0_eq : (box30300_0_gram50_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_0_gram58_run0 := by decide +kernel

private theorem box30300_0_gram58_run : box30300_0_gram50_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_0_gram58_run0 :=
  box30300_0_gram58_run0_eq

def box30300_0_gram58 : Tree 12 := .close 1 0x6054
private theorem box30300_0_gram58_checked : box30300_0_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram58_run (by decide +kernel)

def box30300_0_gram50 : Tree 12 := .split 9 0x93b8b361a94131603120b465a65491542154 5 6 (123495659172804) box30300_0_gram51 box30300_0_gram58
private theorem box30300_0_gram50_checked : box30300_0_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram50_run box30300_0_gram50_left_eq box30300_0_gram50_right_eq box30300_0_gram51_checked box30300_0_gram58_checked

def box30300_0_gram40 : Tree 12 := .split 1 0xb165 4 5 (85065168438236) box30300_0_gram41 box30300_0_gram50
private theorem box30300_0_gram40_checked : box30300_0_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box30300_0_gram40_run box30300_0_gram40_left_eq box30300_0_gram40_right_eq box30300_0_gram41_checked box30300_0_gram50_checked

private def box30300_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_0_gram39_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_0_gram59_run0 : Option (Grid 12) := box30300_0_gram59_run0Rows.map Grid.ofRows
private theorem box30300_0_gram59_run0_eq : (box30300_0_gram39_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_0_gram59_run0 := by decide +kernel

private theorem box30300_0_gram59_run : box30300_0_gram39_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_0_gram59_run0 :=
  box30300_0_gram59_run0_eq

def box30300_0_gram59 : Tree 12 := .close 1 0xb465
private theorem box30300_0_gram59_checked : box30300_0_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box30300_0_gram59_run (by decide +kernel)

def box30300_0_gram39 : Tree 12 := .split 6 0xb194b4652194915460526542 5 6 (142335343496625) box30300_0_gram40 box30300_0_gram59
private theorem box30300_0_gram39_checked : box30300_0_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram39_run box30300_0_gram39_left_eq box30300_0_gram39_right_eq box30300_0_gram40_checked box30300_0_gram59_checked

def box30300_0_gram35 : Tree 12 := .split 1 0x5061 4 5 (61246738316794) box30300_0_gram36 box30300_0_gram39
theorem box30300_0_gram35_checked : box30300_0_gram35.checkToFrom row30300Orientation.signs (fun _ => false) box30300_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_0_gram35_run box30300_0_gram35_left_eq box30300_0_gram35_right_eq box30300_0_gram36_checked box30300_0_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
