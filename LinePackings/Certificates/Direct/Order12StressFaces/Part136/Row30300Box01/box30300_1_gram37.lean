module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box01.Bounds

/-! # Gram checks for row 30300 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram1_right.bind (run row30300Orientation.signs 1 0x5061))).map Grid.toRows)
private def box30300_1_gram37_run0 : Option (Grid 12) := box30300_1_gram37_run0Rows.map Grid.ofRows
private theorem box30300_1_gram37_run0_eq : (box30300_1_gram1_right.bind (run row30300Orientation.signs 1 0x5061)) = box30300_1_gram37_run0 := by decide +kernel

private theorem box30300_1_gram37_run : box30300_1_gram1_right.bind (run row30300Orientation.signs 1 0x5061) = box30300_1_gram37_run0 :=
  box30300_1_gram37_run0_eq

private def box30300_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram37_run0 0 0 4 5 (62142239410324) false).map Grid.toRows)
private def box30300_1_gram37_left : Option (Grid 12) := box30300_1_gram37_leftRows.map Grid.ofRows
private theorem box30300_1_gram37_left_eq : splitChild? row30300Orientation.signs box30300_1_gram37_run0 0 0 4 5 (62142239410324) false = box30300_1_gram37_left := by decide +kernel

private def box30300_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram37_run0 0 0 4 5 (62142239410324) true).map Grid.toRows)
private def box30300_1_gram37_right : Option (Grid 12) := box30300_1_gram37_rightRows.map Grid.ofRows
private theorem box30300_1_gram37_right_eq : splitChild? row30300Orientation.signs box30300_1_gram37_run0 0 0 4 5 (62142239410324) true = box30300_1_gram37_right := by decide +kernel

private def box30300_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram37_left.bind (run row30300Orientation.signs 30 0xb1948210b496819680969654a254915454919061a1956194a9549654915421546052659154919154549191545491915454919051a941312021949154))).map Grid.toRows)
private def box30300_1_gram38_run0 : Option (Grid 12) := box30300_1_gram38_run0Rows.map Grid.ofRows
private theorem box30300_1_gram38_run0_eq : (box30300_1_gram37_left.bind (run row30300Orientation.signs 30 0xb1948210b496819680969654a254915454919061a1956194a9549654915421546052659154919154549191545491915454919051a941312021949154)) = box30300_1_gram38_run0 := by decide +kernel

private theorem box30300_1_gram38_run : box30300_1_gram37_left.bind (run row30300Orientation.signs 30 0xb1948210b496819680969654a254915454919061a1956194a9549654915421546052659154919154549191545491915454919051a941312021949154) = box30300_1_gram38_run0 :=
  box30300_1_gram38_run0_eq

private def box30300_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram38_run0 0 0 5 6 (137208636617825) false).map Grid.toRows)
private def box30300_1_gram38_left : Option (Grid 12) := box30300_1_gram38_leftRows.map Grid.ofRows
private theorem box30300_1_gram38_left_eq : splitChild? row30300Orientation.signs box30300_1_gram38_run0 0 0 5 6 (137208636617825) false = box30300_1_gram38_left := by decide +kernel

private def box30300_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram38_run0 0 0 5 6 (137208636617825) true).map Grid.toRows)
private def box30300_1_gram38_right : Option (Grid 12) := box30300_1_gram38_rightRows.map Grid.ofRows
private theorem box30300_1_gram38_right_eq : splitChild? row30300Orientation.signs box30300_1_gram38_run0 0 0 5 6 (137208636617825) true = box30300_1_gram38_right := by decide +kernel

private def box30300_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram38_left.bind (run row30300Orientation.signs 32 0xba61ba31a631312032a8a3b7b3a7b361a361312032a8829661849864ba549654815421545491a361316096b8a195b594619498648564a9549654a2549154a652605254915061))).map Grid.toRows)
private def box30300_1_gram39_run0 : Option (Grid 12) := box30300_1_gram39_run0Rows.map Grid.ofRows
private theorem box30300_1_gram39_run0_eq : (box30300_1_gram38_left.bind (run row30300Orientation.signs 32 0xba61ba31a631312032a8a3b7b3a7b361a361312032a8829661849864ba549654815421545491a361316096b8a195b594619498648564a9549654a2549154a652605254915061)) = box30300_1_gram39_run0 := by decide +kernel

private def box30300_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram39_run0.bind (run row30300Orientation.signs 3 0xba61ba31a631))).map Grid.toRows)
private def box30300_1_gram39_run32 : Option (Grid 12) := box30300_1_gram39_run32Rows.map Grid.ofRows
private theorem box30300_1_gram39_run32_eq : (box30300_1_gram39_run0.bind (run row30300Orientation.signs 3 0xba61ba31a631)) = box30300_1_gram39_run32 := by decide +kernel

private theorem box30300_1_gram39_run : box30300_1_gram38_left.bind (run row30300Orientation.signs 35 0xba61ba31a631312032a8a3b7b3a7b361a361312032a8829661849864ba549654815421545491a361316096b8a195b594619498648564a9549654a2549154a652605254915061) = box30300_1_gram39_run32 :=
  run_from_eq row30300Orientation.signs 32 3 0xba61ba31a631312032a8a3b7b3a7b361a361312032a8829661849864ba549654815421545491a361316096b8a195b594619498648564a9549654a2549154a652605254915061 box30300_1_gram39_run0_eq (box30300_1_gram39_run32_eq)

def box30300_1_gram39 : Tree 12 := .close 35 0xba61ba31a631312032a8a3b7b3a7b361a361312032a8829661849864ba549654815421545491a361316096b8a195b594619498648564a9549654a2549154a652605254915061
private theorem box30300_1_gram39_checked : box30300_1_gram39.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram39_run (by decide +kernel)

private def box30300_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram38_right.bind (run row30300Orientation.signs 26 0x953193605360312053a8329893b7b3a798b685b6829697b593b5b5648564ba549654536250626052b561b361a361506132603160))).map Grid.toRows)
private def box30300_1_gram40_run0 : Option (Grid 12) := box30300_1_gram40_run0Rows.map Grid.ofRows
private theorem box30300_1_gram40_run0_eq : (box30300_1_gram38_right.bind (run row30300Orientation.signs 26 0x953193605360312053a8329893b7b3a798b685b6829697b593b5b5648564ba549654536250626052b561b361a361506132603160)) = box30300_1_gram40_run0 := by decide +kernel

private theorem box30300_1_gram40_run : box30300_1_gram38_right.bind (run row30300Orientation.signs 26 0x953193605360312053a8329893b7b3a798b685b6829697b593b5b5648564ba549654536250626052b561b361a361506132603160) = box30300_1_gram40_run0 :=
  box30300_1_gram40_run0_eq

def box30300_1_gram40 : Tree 12 := .close 26 0x953193605360312053a8329893b7b3a798b685b6829697b593b5b5648564ba549654536250626052b561b361a361506132603160
private theorem box30300_1_gram40_checked : box30300_1_gram40.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram40_run (by decide +kernel)

def box30300_1_gram38 : Tree 12 := .split 30 0xb1948210b496819680969654a254915454919061a1956194a9549654915421546052659154919154549191545491915454919051a941312021949154 5 6 (137208636617825) box30300_1_gram39 box30300_1_gram40
private theorem box30300_1_gram38_checked : box30300_1_gram38.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram38_run box30300_1_gram38_left_eq box30300_1_gram38_right_eq box30300_1_gram39_checked box30300_1_gram40_checked

private def box30300_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram37_right.bind (run row30300Orientation.signs 5 0xb194b465915460526542))).map Grid.toRows)
private def box30300_1_gram41_run0 : Option (Grid 12) := box30300_1_gram41_run0Rows.map Grid.ofRows
private theorem box30300_1_gram41_run0_eq : (box30300_1_gram37_right.bind (run row30300Orientation.signs 5 0xb194b465915460526542)) = box30300_1_gram41_run0 := by decide +kernel

private theorem box30300_1_gram41_run : box30300_1_gram37_right.bind (run row30300Orientation.signs 5 0xb194b465915460526542) = box30300_1_gram41_run0 :=
  box30300_1_gram41_run0_eq

private def box30300_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram41_run0 0 0 5 6 (141293195731212) false).map Grid.toRows)
private def box30300_1_gram41_left : Option (Grid 12) := box30300_1_gram41_leftRows.map Grid.ofRows
private theorem box30300_1_gram41_left_eq : splitChild? row30300Orientation.signs box30300_1_gram41_run0 0 0 5 6 (141293195731212) false = box30300_1_gram41_left := by decide +kernel

private def box30300_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram41_run0 0 0 5 6 (141293195731212) true).map Grid.toRows)
private def box30300_1_gram41_right : Option (Grid 12) := box30300_1_gram41_rightRows.map Grid.ofRows
private theorem box30300_1_gram41_right_eq : splitChild? row30300Orientation.signs box30300_1_gram41_run0 0 0 5 6 (141293195731212) true = box30300_1_gram41_right := by decide +kernel

private def box30300_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram41_left.bind (run row30300Orientation.signs 1 0xb165))).map Grid.toRows)
private def box30300_1_gram42_run0 : Option (Grid 12) := box30300_1_gram42_run0Rows.map Grid.ofRows
private theorem box30300_1_gram42_run0_eq : (box30300_1_gram41_left.bind (run row30300Orientation.signs 1 0xb165)) = box30300_1_gram42_run0 := by decide +kernel

private theorem box30300_1_gram42_run : box30300_1_gram41_left.bind (run row30300Orientation.signs 1 0xb165) = box30300_1_gram42_run0 :=
  box30300_1_gram42_run0_eq

private def box30300_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram42_run0 0 0 4 5 (85872992000666) false).map Grid.toRows)
private def box30300_1_gram42_left : Option (Grid 12) := box30300_1_gram42_leftRows.map Grid.ofRows
private theorem box30300_1_gram42_left_eq : splitChild? row30300Orientation.signs box30300_1_gram42_run0 0 0 4 5 (85872992000666) false = box30300_1_gram42_left := by decide +kernel

private def box30300_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram42_run0 0 0 4 5 (85872992000666) true).map Grid.toRows)
private def box30300_1_gram42_right : Option (Grid 12) := box30300_1_gram42_rightRows.map Grid.ofRows
private theorem box30300_1_gram42_right_eq : splitChild? row30300Orientation.signs box30300_1_gram42_run0 0 0 4 5 (85872992000666) true = box30300_1_gram42_right := by decide +kernel

private def box30300_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram42_left.bind (run row30300Orientation.signs 9 0xb36131603120a9542154a9422194a2549154))).map Grid.toRows)
private def box30300_1_gram43_run0 : Option (Grid 12) := box30300_1_gram43_run0Rows.map Grid.ofRows
private theorem box30300_1_gram43_run0_eq : (box30300_1_gram42_left.bind (run row30300Orientation.signs 9 0xb36131603120a9542154a9422194a2549154)) = box30300_1_gram43_run0 := by decide +kernel

private theorem box30300_1_gram43_run : box30300_1_gram42_left.bind (run row30300Orientation.signs 9 0xb36131603120a9542154a9422194a2549154) = box30300_1_gram43_run0 :=
  box30300_1_gram43_run0_eq

private def box30300_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram43_run0 0 0 5 6 (123075069108800) false).map Grid.toRows)
private def box30300_1_gram43_left : Option (Grid 12) := box30300_1_gram43_leftRows.map Grid.ofRows
private theorem box30300_1_gram43_left_eq : splitChild? row30300Orientation.signs box30300_1_gram43_run0 0 0 5 6 (123075069108800) false = box30300_1_gram43_left := by decide +kernel

private def box30300_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram43_run0 0 0 5 6 (123075069108800) true).map Grid.toRows)
private def box30300_1_gram43_right : Option (Grid 12) := box30300_1_gram43_rightRows.map Grid.ofRows
private theorem box30300_1_gram43_right_eq : splitChild? row30300Orientation.signs box30300_1_gram43_run0 0 0 5 6 (123075069108800) true = box30300_1_gram43_right := by decide +kernel

private theorem box30300_1_gram44_run : box30300_1_gram43_left.bind (run row30300Orientation.signs 0 0x0) = box30300_1_gram43_left :=
  run_from_zero row30300Orientation.signs 0 box30300_1_gram43_left

private def box30300_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram43_left 0 0 4 5 (74007615705495) false).map Grid.toRows)
private def box30300_1_gram44_left : Option (Grid 12) := box30300_1_gram44_leftRows.map Grid.ofRows
private theorem box30300_1_gram44_left_eq : splitChild? row30300Orientation.signs box30300_1_gram43_left 0 0 4 5 (74007615705495) false = box30300_1_gram44_left := by decide +kernel

private def box30300_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram43_left 0 0 4 5 (74007615705495) true).map Grid.toRows)
private def box30300_1_gram44_right : Option (Grid 12) := box30300_1_gram44_rightRows.map Grid.ofRows
private theorem box30300_1_gram44_right_eq : splitChild? row30300Orientation.signs box30300_1_gram43_left 0 0 4 5 (74007615705495) true = box30300_1_gram44_right := by decide +kernel

private def box30300_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram44_left.bind (run row30300Orientation.signs 8 0xa254a361a195a68542658564a9549154))).map Grid.toRows)
private def box30300_1_gram45_run0 : Option (Grid 12) := box30300_1_gram45_run0Rows.map Grid.ofRows
private theorem box30300_1_gram45_run0_eq : (box30300_1_gram44_left.bind (run row30300Orientation.signs 8 0xa254a361a195a68542658564a9549154)) = box30300_1_gram45_run0 := by decide +kernel

private theorem box30300_1_gram45_run : box30300_1_gram44_left.bind (run row30300Orientation.signs 8 0xa254a361a195a68542658564a9549154) = box30300_1_gram45_run0 :=
  box30300_1_gram45_run0_eq

private def box30300_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram45_run0 0 0 5 6 (113966005797594) false).map Grid.toRows)
private def box30300_1_gram45_left : Option (Grid 12) := box30300_1_gram45_leftRows.map Grid.ofRows
private theorem box30300_1_gram45_left_eq : splitChild? row30300Orientation.signs box30300_1_gram45_run0 0 0 5 6 (113966005797594) false = box30300_1_gram45_left := by decide +kernel

private def box30300_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram45_run0 0 0 5 6 (113966005797594) true).map Grid.toRows)
private def box30300_1_gram45_right : Option (Grid 12) := box30300_1_gram45_rightRows.map Grid.ofRows
private theorem box30300_1_gram45_right_eq : splitChild? row30300Orientation.signs box30300_1_gram45_run0 0 0 5 6 (113966005797594) true = box30300_1_gram45_right := by decide +kernel

private def box30300_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram45_left.bind (run row30300Orientation.signs 14 0x50315321502121303120321053a832a831a6a6858265216585646154))).map Grid.toRows)
private def box30300_1_gram46_run0 : Option (Grid 12) := box30300_1_gram46_run0Rows.map Grid.ofRows
private theorem box30300_1_gram46_run0_eq : (box30300_1_gram45_left.bind (run row30300Orientation.signs 14 0x50315321502121303120321053a832a831a6a6858265216585646154)) = box30300_1_gram46_run0 := by decide +kernel

private theorem box30300_1_gram46_run : box30300_1_gram45_left.bind (run row30300Orientation.signs 14 0x50315321502121303120321053a832a831a6a6858265216585646154) = box30300_1_gram46_run0 :=
  box30300_1_gram46_run0_eq

def box30300_1_gram46 : Tree 12 := .close 14 0x50315321502121303120321053a832a831a6a6858265216585646154
private theorem box30300_1_gram46_checked : box30300_1_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram46_run (by decide +kernel)

private def box30300_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram45_right.bind (run row30300Orientation.signs 32 0x63b993b863a8a3b793b7b3a7a365ba54ba7363a1b361a361936153619341a63153203120321053a832a8b598b3a731a6a685b46582652165619498648564ba549654b561))).map Grid.toRows)
private def box30300_1_gram47_run0 : Option (Grid 12) := box30300_1_gram47_run0Rows.map Grid.ofRows
private theorem box30300_1_gram47_run0_eq : (box30300_1_gram45_right.bind (run row30300Orientation.signs 32 0x63b993b863a8a3b793b7b3a7a365ba54ba7363a1b361a361936153619341a63153203120321053a832a8b598b3a731a6a685b46582652165619498648564ba549654b561)) = box30300_1_gram47_run0 := by decide +kernel

private def box30300_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram47_run0.bind (run row30300Orientation.signs 2 0x63b993b8))).map Grid.toRows)
private def box30300_1_gram47_run32 : Option (Grid 12) := box30300_1_gram47_run32Rows.map Grid.ofRows
private theorem box30300_1_gram47_run32_eq : (box30300_1_gram47_run0.bind (run row30300Orientation.signs 2 0x63b993b8)) = box30300_1_gram47_run32 := by decide +kernel

private theorem box30300_1_gram47_run : box30300_1_gram45_right.bind (run row30300Orientation.signs 34 0x63b993b863a8a3b793b7b3a7a365ba54ba7363a1b361a361936153619341a63153203120321053a832a8b598b3a731a6a685b46582652165619498648564ba549654b561) = box30300_1_gram47_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x63b993b863a8a3b793b7b3a7a365ba54ba7363a1b361a361936153619341a63153203120321053a832a8b598b3a731a6a685b46582652165619498648564ba549654b561 box30300_1_gram47_run0_eq (box30300_1_gram47_run32_eq)

def box30300_1_gram47 : Tree 12 := .close 34 0x63b993b863a8a3b793b7b3a7a365ba54ba7363a1b361a361936153619341a63153203120321053a832a8b598b3a731a6a685b46582652165619498648564ba549654b561
private theorem box30300_1_gram47_checked : box30300_1_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram47_run (by decide +kernel)

def box30300_1_gram45 : Tree 12 := .split 8 0xa254a361a195a68542658564a9549154 5 6 (113966005797594) box30300_1_gram46 box30300_1_gram47
private theorem box30300_1_gram45_checked : box30300_1_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram45_run box30300_1_gram45_left_eq box30300_1_gram45_right_eq box30300_1_gram46_checked box30300_1_gram47_checked

private def box30300_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram44_right.bind (run row30300Orientation.signs 4 0xa361a195a2549154))).map Grid.toRows)
private def box30300_1_gram48_run0 : Option (Grid 12) := box30300_1_gram48_run0Rows.map Grid.ofRows
private theorem box30300_1_gram48_run0_eq : (box30300_1_gram44_right.bind (run row30300Orientation.signs 4 0xa361a195a2549154)) = box30300_1_gram48_run0 := by decide +kernel

private theorem box30300_1_gram48_run : box30300_1_gram44_right.bind (run row30300Orientation.signs 4 0xa361a195a2549154) = box30300_1_gram48_run0 :=
  box30300_1_gram48_run0_eq

private def box30300_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram48_run0 0 0 5 6 (113966005797594) false).map Grid.toRows)
private def box30300_1_gram48_left : Option (Grid 12) := box30300_1_gram48_leftRows.map Grid.ofRows
private theorem box30300_1_gram48_left_eq : splitChild? row30300Orientation.signs box30300_1_gram48_run0 0 0 5 6 (113966005797594) false = box30300_1_gram48_left := by decide +kernel

private def box30300_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram48_run0 0 0 5 6 (113966005797594) true).map Grid.toRows)
private def box30300_1_gram48_right : Option (Grid 12) := box30300_1_gram48_rightRows.map Grid.ofRows
private theorem box30300_1_gram48_right_eq : splitChild? row30300Orientation.signs box30300_1_gram48_run0 0 0 5 6 (113966005797594) true = box30300_1_gram48_right := by decide +kernel

private def box30300_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram48_left.bind (run row30300Orientation.signs 21 0xa253a24343825362321053a83165a2545362a3613120321053a831a6a68582654265216585646154a652))).map Grid.toRows)
private def box30300_1_gram49_run0 : Option (Grid 12) := box30300_1_gram49_run0Rows.map Grid.ofRows
private theorem box30300_1_gram49_run0_eq : (box30300_1_gram48_left.bind (run row30300Orientation.signs 21 0xa253a24343825362321053a83165a2545362a3613120321053a831a6a68582654265216585646154a652)) = box30300_1_gram49_run0 := by decide +kernel

private theorem box30300_1_gram49_run : box30300_1_gram48_left.bind (run row30300Orientation.signs 21 0xa253a24343825362321053a83165a2545362a3613120321053a831a6a68582654265216585646154a652) = box30300_1_gram49_run0 :=
  box30300_1_gram49_run0_eq

def box30300_1_gram49 : Tree 12 := .close 21 0xa253a24343825362321053a83165a2545362a3613120321053a831a6a68582654265216585646154a652
private theorem box30300_1_gram49_checked : box30300_1_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram49_run (by decide +kernel)

private def box30300_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram48_right.bind (run row30300Orientation.signs 32 0x439293615361536031606052a6b15061534153a842b6b2652165b594b194618481544392a3619361316093b8b29885b68196b465826598648564965460525061))).map Grid.toRows)
private def box30300_1_gram50_run0 : Option (Grid 12) := box30300_1_gram50_run0Rows.map Grid.ofRows
private theorem box30300_1_gram50_run0_eq : (box30300_1_gram48_right.bind (run row30300Orientation.signs 32 0x439293615361536031606052a6b15061534153a842b6b2652165b594b194618481544392a3619361316093b8b29885b68196b465826598648564965460525061)) = box30300_1_gram50_run0 := by decide +kernel

private theorem box30300_1_gram50_run : box30300_1_gram48_right.bind (run row30300Orientation.signs 32 0x439293615361536031606052a6b15061534153a842b6b2652165b594b194618481544392a3619361316093b8b29885b68196b465826598648564965460525061) = box30300_1_gram50_run0 :=
  box30300_1_gram50_run0_eq

private def box30300_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram50_run0 0 0 4 5 (79940303853080) false).map Grid.toRows)
private def box30300_1_gram50_left : Option (Grid 12) := box30300_1_gram50_leftRows.map Grid.ofRows
private theorem box30300_1_gram50_left_eq : splitChild? row30300Orientation.signs box30300_1_gram50_run0 0 0 4 5 (79940303853080) false = box30300_1_gram50_left := by decide +kernel

private def box30300_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram50_run0 0 0 4 5 (79940303853080) true).map Grid.toRows)
private def box30300_1_gram50_right : Option (Grid 12) := box30300_1_gram50_rightRows.map Grid.ofRows
private theorem box30300_1_gram50_right_eq : splitChild? row30300Orientation.signs box30300_1_gram50_run0 0 0 4 5 (79940303853080) true = box30300_1_gram50_right := by decide +kernel

private def box30300_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram50_left.bind (run row30300Orientation.signs 14 0x6384635443515341312053a832a843858265316521658564a2546154))).map Grid.toRows)
private def box30300_1_gram51_run0 : Option (Grid 12) := box30300_1_gram51_run0Rows.map Grid.ofRows
private theorem box30300_1_gram51_run0_eq : (box30300_1_gram50_left.bind (run row30300Orientation.signs 14 0x6384635443515341312053a832a843858265316521658564a2546154)) = box30300_1_gram51_run0 := by decide +kernel

private theorem box30300_1_gram51_run : box30300_1_gram50_left.bind (run row30300Orientation.signs 14 0x6384635443515341312053a832a843858265316521658564a2546154) = box30300_1_gram51_run0 :=
  box30300_1_gram51_run0_eq

def box30300_1_gram51 : Tree 12 := .close 14 0x6384635443515341312053a832a843858265316521658564a2546154
private theorem box30300_1_gram51_checked : box30300_1_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram51_run (by decide +kernel)

private def box30300_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram50_right.bind (run row30300Orientation.signs 32 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154ba61a36193615341312096b853a832a842b6a1954385b465b2658265b59461848564a9549654a254915481542154))).map Grid.toRows)
private def box30300_1_gram52_run0 : Option (Grid 12) := box30300_1_gram52_run0Rows.map Grid.ofRows
private theorem box30300_1_gram52_run0_eq : (box30300_1_gram50_right.bind (run row30300Orientation.signs 32 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154ba61a36193615341312096b853a832a842b6a1954385b465b2658265b59461848564a9549654a254915481542154)) = box30300_1_gram52_run0 := by decide +kernel

private def box30300_1_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram52_run0.bind (run row30300Orientation.signs 9 0x923121303120321032a83198a3b793b7b3a7))).map Grid.toRows)
private def box30300_1_gram52_run32 : Option (Grid 12) := box30300_1_gram52_run32Rows.map Grid.ofRows
private theorem box30300_1_gram52_run32_eq : (box30300_1_gram52_run0.bind (run row30300Orientation.signs 9 0x923121303120321032a83198a3b793b7b3a7)) = box30300_1_gram52_run32 := by decide +kernel

private theorem box30300_1_gram52_run : box30300_1_gram50_right.bind (run row30300Orientation.signs 41 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154ba61a36193615341312096b853a832a842b6a1954385b465b2658265b59461848564a9549654a254915481542154) = box30300_1_gram52_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154ba61a36193615341312096b853a832a842b6a1954385b465b2658265b59461848564a9549654a254915481542154 box30300_1_gram52_run0_eq (box30300_1_gram52_run32_eq)

def box30300_1_gram52 : Tree 12 := .close 41 0x923121303120321032a83198a3b793b7b3a797b5b385216531a4b59461849864a2548154ba61a36193615341312096b853a832a842b6a1954385b465b2658265b59461848564a9549654a254915481542154
private theorem box30300_1_gram52_checked : box30300_1_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram52_run (by decide +kernel)

def box30300_1_gram50 : Tree 12 := .split 32 0x439293615361536031606052a6b15061534153a842b6b2652165b594b194618481544392a3619361316093b8b29885b68196b465826598648564965460525061 4 5 (79940303853080) box30300_1_gram51 box30300_1_gram52
private theorem box30300_1_gram50_checked : box30300_1_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram50_run box30300_1_gram50_left_eq box30300_1_gram50_right_eq box30300_1_gram51_checked box30300_1_gram52_checked

def box30300_1_gram48 : Tree 12 := .split 4 0xa361a195a2549154 5 6 (113966005797594) box30300_1_gram49 box30300_1_gram50
private theorem box30300_1_gram48_checked : box30300_1_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram48_run box30300_1_gram48_left_eq box30300_1_gram48_right_eq box30300_1_gram49_checked box30300_1_gram50_checked

def box30300_1_gram44 : Tree 12 := .split 0 0x0 4 5 (74007615705495) box30300_1_gram45 box30300_1_gram48
private theorem box30300_1_gram44_checked : box30300_1_gram44.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram44_run box30300_1_gram44_left_eq box30300_1_gram44_right_eq box30300_1_gram45_checked box30300_1_gram48_checked

private def box30300_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram43_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b8819680965063605290619051506360525063605298645063536096b853a85398b1946184b86498648154a3619361316096b893b885b68196b465b165986485649654506260525061))).map Grid.toRows)
private def box30300_1_gram53_run0 : Option (Grid 12) := box30300_1_gram53_run0Rows.map Grid.ofRows
private theorem box30300_1_gram53_run0_eq : (box30300_1_gram43_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b8819680965063605290619051506360525063605298645063536096b853a85398b1946184b86498648154a3619361316096b893b885b68196b465b165986485649654506260525061)) = box30300_1_gram53_run0 := by decide +kernel

private def box30300_1_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram53_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b88196809650636052))).map Grid.toRows)
private def box30300_1_gram53_run32 : Option (Grid 12) := box30300_1_gram53_run32Rows.map Grid.ofRows
private theorem box30300_1_gram53_run32_eq : (box30300_1_gram53_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b88196809650636052)) = box30300_1_gram53_run32 := by decide +kernel

private def box30300_1_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram53_run32.bind (run row30300Orientation.signs 16 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a3657083))).map Grid.toRows)
private def box30300_1_gram53_run64 : Option (Grid 12) := box30300_1_gram53_run64Rows.map Grid.ofRows
private theorem box30300_1_gram53_run64_eq : (box30300_1_gram53_run32.bind (run row30300Orientation.signs 16 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a3657083)) = box30300_1_gram53_run64 := by decide +kernel

private theorem box30300_1_gram53_run : box30300_1_gram43_right.bind (run row30300Orientation.signs 80 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b8819680965063605290619051506360525063605298645063536096b853a85398b1946184b86498648154a3619361316096b893b885b68196b465b165986485649654506260525061) = box30300_1_gram53_run64 :=
  run_from_eq row30300Orientation.signs 32 48 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b8819680965063605290619051506360525063605298645063536096b853a85398b1946184b86498648154a3619361316096b893b885b68196b465b165986485649654506260525061 box30300_1_gram53_run0_eq (run_from_eq row30300Orientation.signs 32 16 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b88196809650636052 box30300_1_gram53_run32_eq (box30300_1_gram53_run64_eq))

def box30300_1_gram53 : Tree 12 := .close 80 0x93b7b3a7a3955362ba61b361329097609360316093b7b3a731b576a5a365708390636052b36190615341a63197603160431096b893b7b3a7809697b576a561849864708350636052b561b361a36190614051a631316096b8819680965063605290619051506360525063605298645063536096b853a85398b1946184b86498648154a3619361316096b893b885b68196b465b165986485649654506260525061
private theorem box30300_1_gram53_checked : box30300_1_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram53_run (by decide +kernel)

def box30300_1_gram43 : Tree 12 := .split 9 0xb36131603120a9542154a9422194a2549154 5 6 (123075069108800) box30300_1_gram44 box30300_1_gram53
private theorem box30300_1_gram43_checked : box30300_1_gram43.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram43_run box30300_1_gram43_left_eq box30300_1_gram43_right_eq box30300_1_gram44_checked box30300_1_gram53_checked

private def box30300_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram42_right.bind (run row30300Orientation.signs 10 0x93b8b3613120b594b1942154b4652194a6549154))).map Grid.toRows)
private def box30300_1_gram54_run0 : Option (Grid 12) := box30300_1_gram54_run0Rows.map Grid.ofRows
private theorem box30300_1_gram54_run0_eq : (box30300_1_gram42_right.bind (run row30300Orientation.signs 10 0x93b8b3613120b594b1942154b4652194a6549154)) = box30300_1_gram54_run0 := by decide +kernel

private theorem box30300_1_gram54_run : box30300_1_gram42_right.bind (run row30300Orientation.signs 10 0x93b8b3613120b594b1942154b4652194a6549154) = box30300_1_gram54_run0 :=
  box30300_1_gram54_run0_eq

private def box30300_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram54_run0 0 0 5 6 (123075069108800) false).map Grid.toRows)
private def box30300_1_gram54_left : Option (Grid 12) := box30300_1_gram54_leftRows.map Grid.ofRows
private theorem box30300_1_gram54_left_eq : splitChild? row30300Orientation.signs box30300_1_gram54_run0 0 0 5 6 (123075069108800) false = box30300_1_gram54_left := by decide +kernel

private def box30300_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram54_run0 0 0 5 6 (123075069108800) true).map Grid.toRows)
private def box30300_1_gram54_right : Option (Grid 12) := box30300_1_gram54_rightRows.map Grid.ofRows
private theorem box30300_1_gram54_right_eq : splitChild? row30300Orientation.signs box30300_1_gram54_run0 0 0 5 6 (123075069108800) true = box30300_1_gram54_right := by decide +kernel

private def box30300_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram54_left.bind (run row30300Orientation.signs 4 0x75baba61a942a265))).map Grid.toRows)
private def box30300_1_gram55_run0 : Option (Grid 12) := box30300_1_gram55_run0Rows.map Grid.ofRows
private theorem box30300_1_gram55_run0_eq : (box30300_1_gram54_left.bind (run row30300Orientation.signs 4 0x75baba61a942a265)) = box30300_1_gram55_run0 := by decide +kernel

private theorem box30300_1_gram55_run : box30300_1_gram54_left.bind (run row30300Orientation.signs 4 0x75baba61a942a265) = box30300_1_gram55_run0 :=
  box30300_1_gram55_run0_eq

private def box30300_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram55_run0 0 0 4 5 (97738368295837) false).map Grid.toRows)
private def box30300_1_gram55_left : Option (Grid 12) := box30300_1_gram55_leftRows.map Grid.ofRows
private theorem box30300_1_gram55_left_eq : splitChild? row30300Orientation.signs box30300_1_gram55_run0 0 0 4 5 (97738368295837) false = box30300_1_gram55_left := by decide +kernel

private def box30300_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram55_run0 0 0 4 5 (97738368295837) true).map Grid.toRows)
private def box30300_1_gram55_right : Option (Grid 12) := box30300_1_gram55_rightRows.map Grid.ofRows
private theorem box30300_1_gram55_right_eq : splitChild? row30300Orientation.signs box30300_1_gram55_run0 0 0 4 5 (97738368295837) true = box30300_1_gram55_right := by decide +kernel

private def box30300_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram55_left.bind (run row30300Orientation.signs 12 0xa36131606184a6b18196a195b594b194a954965491548154))).map Grid.toRows)
private def box30300_1_gram56_run0 : Option (Grid 12) := box30300_1_gram56_run0Rows.map Grid.ofRows
private theorem box30300_1_gram56_run0_eq : (box30300_1_gram55_left.bind (run row30300Orientation.signs 12 0xa36131606184a6b18196a195b594b194a954965491548154)) = box30300_1_gram56_run0 := by decide +kernel

private theorem box30300_1_gram56_run : box30300_1_gram55_left.bind (run row30300Orientation.signs 12 0xa36131606184a6b18196a195b594b194a954965491548154) = box30300_1_gram56_run0 :=
  box30300_1_gram56_run0_eq

private def box30300_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram56_run0 0 0 5 6 (113966005797594) false).map Grid.toRows)
private def box30300_1_gram56_left : Option (Grid 12) := box30300_1_gram56_leftRows.map Grid.ofRows
private theorem box30300_1_gram56_left_eq : splitChild? row30300Orientation.signs box30300_1_gram56_run0 0 0 5 6 (113966005797594) false = box30300_1_gram56_left := by decide +kernel

private def box30300_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram56_run0 0 0 5 6 (113966005797594) true).map Grid.toRows)
private def box30300_1_gram56_right : Option (Grid 12) := box30300_1_gram56_rightRows.map Grid.ofRows
private theorem box30300_1_gram56_right_eq : splitChild? row30300Orientation.signs box30300_1_gram56_run0 0 0 5 6 (113966005797594) true = box30300_1_gram56_right := by decide +kernel

private def box30300_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram56_left.bind (run row30300Orientation.signs 16 0x93b7b3a797b5b361a3619361316075ba63a86052ba61506161848154b1658564))).map Grid.toRows)
private def box30300_1_gram57_run0 : Option (Grid 12) := box30300_1_gram57_run0Rows.map Grid.ofRows
private theorem box30300_1_gram57_run0_eq : (box30300_1_gram56_left.bind (run row30300Orientation.signs 16 0x93b7b3a797b5b361a3619361316075ba63a86052ba61506161848154b1658564)) = box30300_1_gram57_run0 := by decide +kernel

private theorem box30300_1_gram57_run : box30300_1_gram56_left.bind (run row30300Orientation.signs 16 0x93b7b3a797b5b361a3619361316075ba63a86052ba61506161848154b1658564) = box30300_1_gram57_run0 :=
  box30300_1_gram57_run0_eq

private def box30300_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram57_run0 0 0 4 5 (91805680148251) false).map Grid.toRows)
private def box30300_1_gram57_left : Option (Grid 12) := box30300_1_gram57_leftRows.map Grid.ofRows
private theorem box30300_1_gram57_left_eq : splitChild? row30300Orientation.signs box30300_1_gram57_run0 0 0 4 5 (91805680148251) false = box30300_1_gram57_left := by decide +kernel

private def box30300_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram57_run0 0 0 4 5 (91805680148251) true).map Grid.toRows)
private def box30300_1_gram57_right : Option (Grid 12) := box30300_1_gram57_rightRows.map Grid.ofRows
private theorem box30300_1_gram57_right_eq : splitChild? row30300Orientation.signs box30300_1_gram57_run0 0 0 4 5 (91805680148251) true = box30300_1_gram57_right := by decide +kernel

private def box30300_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram57_left.bind (run row30300Orientation.signs 32 0x63b7b38553a476934382536297619361976071303120321063a893b7b3a770963265316543926052a6b176a1b361a3615361906150619051316053a8539897b571a5a19582652165b594b1948564a954965491546154))).map Grid.toRows)
private def box30300_1_gram58_run0 : Option (Grid 12) := box30300_1_gram58_run0Rows.map Grid.ofRows
private theorem box30300_1_gram58_run0_eq : (box30300_1_gram57_left.bind (run row30300Orientation.signs 32 0x63b7b38553a476934382536297619361976071303120321063a893b7b3a770963265316543926052a6b176a1b361a3615361906150619051316053a8539897b571a5a19582652165b594b1948564a954965491546154)) = box30300_1_gram58_run0 := by decide +kernel

private def box30300_1_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram58_run0.bind (run row30300Orientation.signs 11 0x63b7b38553a476934382536297619361976071303120))).map Grid.toRows)
private def box30300_1_gram58_run32 : Option (Grid 12) := box30300_1_gram58_run32Rows.map Grid.ofRows
private theorem box30300_1_gram58_run32_eq : (box30300_1_gram58_run0.bind (run row30300Orientation.signs 11 0x63b7b38553a476934382536297619361976071303120)) = box30300_1_gram58_run32 := by decide +kernel

private theorem box30300_1_gram58_run : box30300_1_gram57_left.bind (run row30300Orientation.signs 43 0x63b7b38553a476934382536297619361976071303120321063a893b7b3a770963265316543926052a6b176a1b361a3615361906150619051316053a8539897b571a5a19582652165b594b1948564a954965491546154) = box30300_1_gram58_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x63b7b38553a476934382536297619361976071303120321063a893b7b3a770963265316543926052a6b176a1b361a3615361906150619051316053a8539897b571a5a19582652165b594b1948564a954965491546154 box30300_1_gram58_run0_eq (box30300_1_gram58_run32_eq)

def box30300_1_gram58 : Tree 12 := .close 43 0x63b7b38553a476934382536297619361976071303120321063a893b7b3a770963265316543926052a6b176a1b361a3615361906150619051316053a8539897b571a5a19582652165b594b1948564a954965491546154
private theorem box30300_1_gram58_checked : box30300_1_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram57_left = true :=
  Tree.checkToFrom_close_eq box30300_1_gram58_run (by decide +kernel)

private def box30300_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram57_right.bind (run row30300Orientation.signs 32 0x6391312063a83298319893b7b3a797b5216575a431a4b59461849864925481544382a6b1b361a36193613160321075ba96b863a843963196a195b865b465746582652165b594b194618498648564a954a654965491548154))).map Grid.toRows)
private def box30300_1_gram59_run0 : Option (Grid 12) := box30300_1_gram59_run0Rows.map Grid.ofRows
private theorem box30300_1_gram59_run0_eq : (box30300_1_gram57_right.bind (run row30300Orientation.signs 32 0x6391312063a83298319893b7b3a797b5216575a431a4b59461849864925481544382a6b1b361a36193613160321075ba96b863a843963196a195b865b465746582652165b594b194618498648564a954a654965491548154)) = box30300_1_gram59_run0 := by decide +kernel

private def box30300_1_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram59_run0.bind (run row30300Orientation.signs 12 0x6391312063a83298319893b7b3a797b5216575a431a4b594))).map Grid.toRows)
private def box30300_1_gram59_run32 : Option (Grid 12) := box30300_1_gram59_run32Rows.map Grid.ofRows
private theorem box30300_1_gram59_run32_eq : (box30300_1_gram59_run0.bind (run row30300Orientation.signs 12 0x6391312063a83298319893b7b3a797b5216575a431a4b594)) = box30300_1_gram59_run32 := by decide +kernel

private theorem box30300_1_gram59_run : box30300_1_gram57_right.bind (run row30300Orientation.signs 44 0x6391312063a83298319893b7b3a797b5216575a431a4b59461849864925481544382a6b1b361a36193613160321075ba96b863a843963196a195b865b465746582652165b594b194618498648564a954a654965491548154) = box30300_1_gram59_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x6391312063a83298319893b7b3a797b5216575a431a4b59461849864925481544382a6b1b361a36193613160321075ba96b863a843963196a195b865b465746582652165b594b194618498648564a954a654965491548154 box30300_1_gram59_run0_eq (box30300_1_gram59_run32_eq)

def box30300_1_gram59 : Tree 12 := .close 44 0x6391312063a83298319893b7b3a797b5216575a431a4b59461849864925481544382a6b1b361a36193613160321075ba96b863a843963196a195b865b465746582652165b594b194618498648564a954a654965491548154
private theorem box30300_1_gram59_checked : box30300_1_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram59_run (by decide +kernel)

def box30300_1_gram57 : Tree 12 := .split 16 0x93b7b3a797b5b361a3619361316075ba63a86052ba61506161848154b1658564 4 5 (91805680148251) box30300_1_gram58 box30300_1_gram59
private theorem box30300_1_gram57_checked : box30300_1_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram56_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram57_run box30300_1_gram57_left_eq box30300_1_gram57_right_eq box30300_1_gram58_checked box30300_1_gram59_checked

private def box30300_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram56_right.bind (run row30300Orientation.signs 20 0x93b7b3a797b575a4b594b361a3619361312063a832a8b4657465a2658265b16521658564a6549654))).map Grid.toRows)
private def box30300_1_gram60_run0 : Option (Grid 12) := box30300_1_gram60_run0Rows.map Grid.ofRows
private theorem box30300_1_gram60_run0_eq : (box30300_1_gram56_right.bind (run row30300Orientation.signs 20 0x93b7b3a797b575a4b594b361a3619361312063a832a8b4657465a2658265b16521658564a6549654)) = box30300_1_gram60_run0 := by decide +kernel

private theorem box30300_1_gram60_run : box30300_1_gram56_right.bind (run row30300Orientation.signs 20 0x93b7b3a797b575a4b594b361a3619361312063a832a8b4657465a2658265b16521658564a6549654) = box30300_1_gram60_run0 :=
  box30300_1_gram60_run0_eq

def box30300_1_gram60 : Tree 12 := .close 20 0x93b7b3a797b575a4b594b361a3619361312063a832a8b4657465a2658265b16521658564a6549654
private theorem box30300_1_gram60_checked : box30300_1_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram60_run (by decide +kernel)

def box30300_1_gram56 : Tree 12 := .split 12 0xa36131606184a6b18196a195b594b194a954965491548154 5 6 (113966005797594) box30300_1_gram57 box30300_1_gram60
private theorem box30300_1_gram56_checked : box30300_1_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram55_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram56_run box30300_1_gram56_left_eq box30300_1_gram56_right_eq box30300_1_gram57_checked box30300_1_gram60_checked

private def box30300_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram55_right.bind (run row30300Orientation.signs 32 0x6391312063a8329893b78296b37697b59285216575a4b594618498648154a6b176a1b361a361316075ba96b8b59881b561b5a1957195b865b46574658265b165b19461949864b5648564a954a65496549154))).map Grid.toRows)
private def box30300_1_gram61_run0 : Option (Grid 12) := box30300_1_gram61_run0Rows.map Grid.ofRows
private theorem box30300_1_gram61_run0_eq : (box30300_1_gram55_right.bind (run row30300Orientation.signs 32 0x6391312063a8329893b78296b37697b59285216575a4b594618498648154a6b176a1b361a361316075ba96b8b59881b561b5a1957195b865b46574658265b165b19461949864b5648564a954a65496549154)) = box30300_1_gram61_run0 := by decide +kernel

private def box30300_1_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram61_run0.bind (run row30300Orientation.signs 9 0x6391312063a8329893b78296b37697b59285))).map Grid.toRows)
private def box30300_1_gram61_run32 : Option (Grid 12) := box30300_1_gram61_run32Rows.map Grid.ofRows
private theorem box30300_1_gram61_run32_eq : (box30300_1_gram61_run0.bind (run row30300Orientation.signs 9 0x6391312063a8329893b78296b37697b59285)) = box30300_1_gram61_run32 := by decide +kernel

private theorem box30300_1_gram61_run : box30300_1_gram55_right.bind (run row30300Orientation.signs 41 0x6391312063a8329893b78296b37697b59285216575a4b594618498648154a6b176a1b361a361316075ba96b8b59881b561b5a1957195b865b46574658265b165b19461949864b5648564a954a65496549154) = box30300_1_gram61_run32 :=
  run_from_eq row30300Orientation.signs 32 9 0x6391312063a8329893b78296b37697b59285216575a4b594618498648154a6b176a1b361a361316075ba96b8b59881b561b5a1957195b865b46574658265b165b19461949864b5648564a954a65496549154 box30300_1_gram61_run0_eq (box30300_1_gram61_run32_eq)

def box30300_1_gram61 : Tree 12 := .close 41 0x6391312063a8329893b78296b37697b59285216575a4b594618498648154a6b176a1b361a361316075ba96b8b59881b561b5a1957195b865b46574658265b165b19461949864b5648564a954a65496549154
private theorem box30300_1_gram61_checked : box30300_1_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram61_run (by decide +kernel)

def box30300_1_gram55 : Tree 12 := .split 4 0x75baba61a942a265 4 5 (97738368295837) box30300_1_gram56 box30300_1_gram61
private theorem box30300_1_gram55_checked : box30300_1_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram54_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram55_run box30300_1_gram55_left_eq box30300_1_gram55_right_eq box30300_1_gram56_checked box30300_1_gram61_checked

private def box30300_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram54_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_1_gram62_run0 : Option (Grid 12) := box30300_1_gram62_run0Rows.map Grid.ofRows
private theorem box30300_1_gram62_run0_eq : (box30300_1_gram54_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_1_gram62_run0 := by decide +kernel

private theorem box30300_1_gram62_run : box30300_1_gram54_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_1_gram62_run0 :=
  box30300_1_gram62_run0_eq

def box30300_1_gram62 : Tree 12 := .close 1 0x6054
private theorem box30300_1_gram62_checked : box30300_1_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram62_run (by decide +kernel)

def box30300_1_gram54 : Tree 12 := .split 10 0x93b8b3613120b594b1942154b4652194a6549154 5 6 (123075069108800) box30300_1_gram55 box30300_1_gram62
private theorem box30300_1_gram54_checked : box30300_1_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram54_run box30300_1_gram54_left_eq box30300_1_gram54_right_eq box30300_1_gram55_checked box30300_1_gram62_checked

def box30300_1_gram42 : Tree 12 := .split 1 0xb165 4 5 (85872992000666) box30300_1_gram43 box30300_1_gram54
private theorem box30300_1_gram42_checked : box30300_1_gram42.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box30300_1_gram42_run box30300_1_gram42_left_eq box30300_1_gram42_right_eq box30300_1_gram43_checked box30300_1_gram54_checked

private def box30300_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram41_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_1_gram63_run0 : Option (Grid 12) := box30300_1_gram63_run0Rows.map Grid.ofRows
private theorem box30300_1_gram63_run0_eq : (box30300_1_gram41_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_1_gram63_run0 := by decide +kernel

private theorem box30300_1_gram63_run : box30300_1_gram41_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_1_gram63_run0 :=
  box30300_1_gram63_run0_eq

def box30300_1_gram63 : Tree 12 := .close 1 0xb465
private theorem box30300_1_gram63_checked : box30300_1_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box30300_1_gram63_run (by decide +kernel)

def box30300_1_gram41 : Tree 12 := .split 5 0xb194b465915460526542 5 6 (141293195731212) box30300_1_gram42 box30300_1_gram63
private theorem box30300_1_gram41_checked : box30300_1_gram41.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram41_run box30300_1_gram41_left_eq box30300_1_gram41_right_eq box30300_1_gram42_checked box30300_1_gram63_checked

def box30300_1_gram37 : Tree 12 := .split 1 0x5061 4 5 (62142239410324) box30300_1_gram38 box30300_1_gram41
theorem box30300_1_gram37_checked : box30300_1_gram37.checkToFrom row30300Orientation.signs (fun _ => false) box30300_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_1_gram37_run box30300_1_gram37_left_eq box30300_1_gram37_right_eq box30300_1_gram38_checked box30300_1_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
