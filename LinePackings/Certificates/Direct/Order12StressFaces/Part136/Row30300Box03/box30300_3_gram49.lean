module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box03.Bounds

/-! # Gram checks for row 30300 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram1_right.bind (run row30300Orientation.signs 7 0x605265b1b19485b6b465b1655061))).map Grid.toRows)
private def box30300_3_gram49_run0 : Option (Grid 12) := box30300_3_gram49_run0Rows.map Grid.ofRows
private theorem box30300_3_gram49_run0_eq : (box30300_3_gram1_right.bind (run row30300Orientation.signs 7 0x605265b1b19485b6b465b1655061)) = box30300_3_gram49_run0 := by decide +kernel

private theorem box30300_3_gram49_run : box30300_3_gram1_right.bind (run row30300Orientation.signs 7 0x605265b1b19485b6b465b1655061) = box30300_3_gram49_run0 :=
  box30300_3_gram49_run0_eq

private def box30300_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram49_run0 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box30300_3_gram49_left : Option (Grid 12) := box30300_3_gram49_leftRows.map Grid.ofRows
private theorem box30300_3_gram49_left_eq : splitChild? row30300Orientation.signs box30300_3_gram49_run0 0 0 4 5 (63937605559042) false = box30300_3_gram49_left := by decide +kernel

private def box30300_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram49_run0 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box30300_3_gram49_right : Option (Grid 12) := box30300_3_gram49_rightRows.map Grid.ofRows
private theorem box30300_3_gram49_right_eq : splitChild? row30300Orientation.signs box30300_3_gram49_run0 0 0 4 5 (63937605559042) true = box30300_3_gram49_right := by decide +kernel

private def box30300_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram49_left.bind (run row30300Orientation.signs 32 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864ba54a95496549154549196b8b496b594986496549154549196b8b49698649654915454919154549191545491915454919154549191545491a941312021949154))).map Grid.toRows)
private def box30300_3_gram50_run0 : Option (Grid 12) := box30300_3_gram50_run0Rows.map Grid.ofRows
private theorem box30300_3_gram50_run0_eq : (box30300_3_gram49_left.bind (run row30300Orientation.signs 32 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864ba54a95496549154549196b8b496b594986496549154549196b8b49698649654915454919154549191545491915454919154549191545491a941312021949154)) = box30300_3_gram50_run0 := by decide +kernel

private def box30300_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram50_run0.bind (run row30300Orientation.signs 17 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864))).map Grid.toRows)
private def box30300_3_gram50_run32 : Option (Grid 12) := box30300_3_gram50_run32Rows.map Grid.ofRows
private theorem box30300_3_gram50_run32_eq : (box30300_3_gram50_run0.bind (run row30300Orientation.signs 17 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864)) = box30300_3_gram50_run32 := by decide +kernel

private theorem box30300_3_gram50_run : box30300_3_gram49_left.bind (run row30300Orientation.signs 49 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864ba54a95496549154549196b8b496b594986496549154549196b8b49698649654915454919154549191545491915454919154549191545491a941312021949154) = box30300_3_gram50_run32 :=
  run_from_eq row30300Orientation.signs 32 17 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864ba54a95496549154549196b8b496b594986496549154549196b8b49698649654915454919154549191545491915454919154549191545491a941312021949154 box30300_3_gram50_run0_eq (box30300_3_gram50_run32_eq)

private def box30300_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram50_run32 0 0 5 6 (135437778434889) false).map Grid.toRows)
private def box30300_3_gram50_left : Option (Grid 12) := box30300_3_gram50_leftRows.map Grid.ofRows
private theorem box30300_3_gram50_left_eq : splitChild? row30300Orientation.signs box30300_3_gram50_run32 0 0 5 6 (135437778434889) false = box30300_3_gram50_left := by decide +kernel

private def box30300_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram50_run32 0 0 5 6 (135437778434889) true).map Grid.toRows)
private def box30300_3_gram50_right : Option (Grid 12) := box30300_3_gram50_rightRows.map Grid.ofRows
private theorem box30300_3_gram50_right_eq : splitChild? row30300Orientation.signs box30300_3_gram50_run32 0 0 5 6 (135437778434889) true = box30300_3_gram50_right := by decide +kernel

private def box30300_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram50_left.bind (run row30300Orientation.signs 8 0xa361316061848154215481968564a652))).map Grid.toRows)
private def box30300_3_gram51_run0 : Option (Grid 12) := box30300_3_gram51_run0Rows.map Grid.ofRows
private theorem box30300_3_gram51_run0_eq : (box30300_3_gram50_left.bind (run row30300Orientation.signs 8 0xa361316061848154215481968564a652)) = box30300_3_gram51_run0 := by decide +kernel

private theorem box30300_3_gram51_run : box30300_3_gram50_left.bind (run row30300Orientation.signs 8 0xa361316061848154215481968564a652) = box30300_3_gram51_run0 :=
  box30300_3_gram51_run0_eq

private def box30300_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram51_run0 0 0 5 6 (120341756244363) false).map Grid.toRows)
private def box30300_3_gram51_left : Option (Grid 12) := box30300_3_gram51_leftRows.map Grid.ofRows
private theorem box30300_3_gram51_left_eq : splitChild? row30300Orientation.signs box30300_3_gram51_run0 0 0 5 6 (120341756244363) false = box30300_3_gram51_left := by decide +kernel

private def box30300_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram51_run0 0 0 5 6 (120341756244363) true).map Grid.toRows)
private def box30300_3_gram51_right : Option (Grid 12) := box30300_3_gram51_rightRows.map Grid.ofRows
private theorem box30300_3_gram51_right_eq : splitChild? row30300Orientation.signs box30300_3_gram51_run0 0 0 5 6 (120341756244363) true = box30300_3_gram51_right := by decide +kernel

private def box30300_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram51_left.bind (run row30300Orientation.signs 12 0x532121303120321053a832a831a6a6858265216585646154))).map Grid.toRows)
private def box30300_3_gram52_run0 : Option (Grid 12) := box30300_3_gram52_run0Rows.map Grid.ofRows
private theorem box30300_3_gram52_run0_eq : (box30300_3_gram51_left.bind (run row30300Orientation.signs 12 0x532121303120321053a832a831a6a6858265216585646154)) = box30300_3_gram52_run0 := by decide +kernel

private theorem box30300_3_gram52_run : box30300_3_gram51_left.bind (run row30300Orientation.signs 12 0x532121303120321053a832a831a6a6858265216585646154) = box30300_3_gram52_run0 :=
  box30300_3_gram52_run0_eq

def box30300_3_gram52 : Tree 12 := .close 12 0x532121303120321053a832a831a6a6858265216585646154
private theorem box30300_3_gram52_checked : box30300_3_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram52_run (by decide +kernel)

private def box30300_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram51_right.bind (run row30300Orientation.signs 27 0xb39797a5938575b353b1b3a1ba61a3619361a6315320312075ba93b853a832a8b3a78296b16521656194ba64b5648564ba549654b561))).map Grid.toRows)
private def box30300_3_gram53_run0 : Option (Grid 12) := box30300_3_gram53_run0Rows.map Grid.ofRows
private theorem box30300_3_gram53_run0_eq : (box30300_3_gram51_right.bind (run row30300Orientation.signs 27 0xb39797a5938575b353b1b3a1ba61a3619361a6315320312075ba93b853a832a8b3a78296b16521656194ba64b5648564ba549654b561)) = box30300_3_gram53_run0 := by decide +kernel

private theorem box30300_3_gram53_run : box30300_3_gram51_right.bind (run row30300Orientation.signs 27 0xb39797a5938575b353b1b3a1ba61a3619361a6315320312075ba93b853a832a8b3a78296b16521656194ba64b5648564ba549654b561) = box30300_3_gram53_run0 :=
  box30300_3_gram53_run0_eq

def box30300_3_gram53 : Tree 12 := .close 27 0xb39797a5938575b353b1b3a1ba61a3619361a6315320312075ba93b853a832a8b3a78296b16521656194ba64b5648564ba549654b561
private theorem box30300_3_gram53_checked : box30300_3_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram53_run (by decide +kernel)

def box30300_3_gram51 : Tree 12 := .split 8 0xa361316061848154215481968564a652 5 6 (120341756244363) box30300_3_gram52 box30300_3_gram53
private theorem box30300_3_gram51_checked : box30300_3_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram51_run box30300_3_gram51_left_eq box30300_3_gram51_right_eq box30300_3_gram52_checked box30300_3_gram53_checked

private def box30300_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram50_right.bind (run row30300Orientation.signs 32 0x43814351536031605320312065b853a8329893b7b3a798b685b681b6b8968296819697b593b5b1656194b5648564ba549654215453625062605265915491b561b361a36150613160))).map Grid.toRows)
private def box30300_3_gram54_run0 : Option (Grid 12) := box30300_3_gram54_run0Rows.map Grid.ofRows
private theorem box30300_3_gram54_run0_eq : (box30300_3_gram50_right.bind (run row30300Orientation.signs 32 0x43814351536031605320312065b853a8329893b7b3a798b685b681b6b8968296819697b593b5b1656194b5648564ba549654215453625062605265915491b561b361a36150613160)) = box30300_3_gram54_run0 := by decide +kernel

private def box30300_3_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram54_run0.bind (run row30300Orientation.signs 4 0x4381435153603160))).map Grid.toRows)
private def box30300_3_gram54_run32 : Option (Grid 12) := box30300_3_gram54_run32Rows.map Grid.ofRows
private theorem box30300_3_gram54_run32_eq : (box30300_3_gram54_run0.bind (run row30300Orientation.signs 4 0x4381435153603160)) = box30300_3_gram54_run32 := by decide +kernel

private theorem box30300_3_gram54_run : box30300_3_gram50_right.bind (run row30300Orientation.signs 36 0x43814351536031605320312065b853a8329893b7b3a798b685b681b6b8968296819697b593b5b1656194b5648564ba549654215453625062605265915491b561b361a36150613160) = box30300_3_gram54_run32 :=
  run_from_eq row30300Orientation.signs 32 4 0x43814351536031605320312065b853a8329893b7b3a798b685b681b6b8968296819697b593b5b1656194b5648564ba549654215453625062605265915491b561b361a36150613160 box30300_3_gram54_run0_eq (box30300_3_gram54_run32_eq)

def box30300_3_gram54 : Tree 12 := .close 36 0x43814351536031605320312065b853a8329893b7b3a798b685b681b6b8968296819697b593b5b1656194b5648564ba549654215453625062605265915491b561b361a36150613160
private theorem box30300_3_gram54_checked : box30300_3_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram54_run (by decide +kernel)

def box30300_3_gram50 : Tree 12 := .split 49 0xa195b1946194a9549654a25491546052a6b15491506196b8b496a195b19461949864ba54a95496549154549196b8b496b594986496549154549196b8b49698649654915454919154549191545491915454919154549191545491a941312021949154 5 6 (135437778434889) box30300_3_gram51 box30300_3_gram54
private theorem box30300_3_gram50_checked : box30300_3_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram49_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram50_run box30300_3_gram50_left_eq box30300_3_gram50_right_eq box30300_3_gram51_checked box30300_3_gram54_checked

private def box30300_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram49_right.bind (run row30300Orientation.signs 2 0xb194b465))).map Grid.toRows)
private def box30300_3_gram55_run0 : Option (Grid 12) := box30300_3_gram55_run0Rows.map Grid.ofRows
private theorem box30300_3_gram55_run0_eq : (box30300_3_gram49_right.bind (run row30300Orientation.signs 2 0xb194b465)) = box30300_3_gram55_run0 := by decide +kernel

private theorem box30300_3_gram55_run : box30300_3_gram49_right.bind (run row30300Orientation.signs 2 0xb194b465) = box30300_3_gram55_run0 :=
  box30300_3_gram55_run0_eq

private def box30300_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram55_run0 0 0 5 6 (139172907225972) false).map Grid.toRows)
private def box30300_3_gram55_left : Option (Grid 12) := box30300_3_gram55_leftRows.map Grid.ofRows
private theorem box30300_3_gram55_left_eq : splitChild? row30300Orientation.signs box30300_3_gram55_run0 0 0 5 6 (139172907225972) false = box30300_3_gram55_left := by decide +kernel

private def box30300_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram55_run0 0 0 5 6 (139172907225972) true).map Grid.toRows)
private def box30300_3_gram55_right : Option (Grid 12) := box30300_3_gram55_rightRows.map Grid.ofRows
private theorem box30300_3_gram55_right_eq : splitChild? row30300Orientation.signs box30300_3_gram55_run0 0 0 5 6 (139172907225972) true = box30300_3_gram55_right := by decide +kernel

private theorem box30300_3_gram56_run : box30300_3_gram55_left.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram55_left :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram55_left

private def box30300_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram55_left 0 0 4 5 (87492275760242) false).map Grid.toRows)
private def box30300_3_gram56_left : Option (Grid 12) := box30300_3_gram56_leftRows.map Grid.ofRows
private theorem box30300_3_gram56_left_eq : splitChild? row30300Orientation.signs box30300_3_gram55_left 0 0 4 5 (87492275760242) false = box30300_3_gram56_left := by decide +kernel

private def box30300_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram55_left 0 0 4 5 (87492275760242) true).map Grid.toRows)
private def box30300_3_gram56_right : Option (Grid 12) := box30300_3_gram56_rightRows.map Grid.ofRows
private theorem box30300_3_gram56_right_eq : splitChild? row30300Orientation.signs box30300_3_gram55_left 0 0 4 5 (87492275760242) true = box30300_3_gram56_right := by decide +kernel

private def box30300_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram56_left.bind (run row30300Orientation.signs 6 0x316031202154a94121949154))).map Grid.toRows)
private def box30300_3_gram57_run0 : Option (Grid 12) := box30300_3_gram57_run0Rows.map Grid.ofRows
private theorem box30300_3_gram57_run0_eq : (box30300_3_gram56_left.bind (run row30300Orientation.signs 6 0x316031202154a94121949154)) = box30300_3_gram57_run0 := by decide +kernel

private theorem box30300_3_gram57_run : box30300_3_gram56_left.bind (run row30300Orientation.signs 6 0x316031202154a94121949154) = box30300_3_gram57_run0 :=
  box30300_3_gram57_run0_eq

private def box30300_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram57_run0 0 0 5 6 (122209320639905) false).map Grid.toRows)
private def box30300_3_gram57_left : Option (Grid 12) := box30300_3_gram57_leftRows.map Grid.ofRows
private theorem box30300_3_gram57_left_eq : splitChild? row30300Orientation.signs box30300_3_gram57_run0 0 0 5 6 (122209320639905) false = box30300_3_gram57_left := by decide +kernel

private def box30300_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram57_run0 0 0 5 6 (122209320639905) true).map Grid.toRows)
private def box30300_3_gram57_right : Option (Grid 12) := box30300_3_gram57_rightRows.map Grid.ofRows
private theorem box30300_3_gram57_right_eq : splitChild? row30300Orientation.signs box30300_3_gram57_run0 0 0 5 6 (122209320639905) true = box30300_3_gram57_right := by decide +kernel

private theorem box30300_3_gram58_run : box30300_3_gram57_left.bind (run row30300Orientation.signs 0 0x0) = box30300_3_gram57_left :=
  run_from_zero row30300Orientation.signs 0 box30300_3_gram57_left

private def box30300_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram57_left 0 0 4 5 (75714940659642) false).map Grid.toRows)
private def box30300_3_gram58_left : Option (Grid 12) := box30300_3_gram58_leftRows.map Grid.ofRows
private theorem box30300_3_gram58_left_eq : splitChild? row30300Orientation.signs box30300_3_gram57_left 0 0 4 5 (75714940659642) false = box30300_3_gram58_left := by decide +kernel

private def box30300_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram57_left 0 0 4 5 (75714940659642) true).map Grid.toRows)
private def box30300_3_gram58_right : Option (Grid 12) := box30300_3_gram58_rightRows.map Grid.ofRows
private theorem box30300_3_gram58_right_eq : splitChild? row30300Orientation.signs box30300_3_gram57_left 0 0 4 5 (75714940659642) true = box30300_3_gram58_right := by decide +kernel

private def box30300_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram58_left.bind (run row30300Orientation.signs 12 0xa36131606184a25481548196a195a6858564a95496549154))).map Grid.toRows)
private def box30300_3_gram59_run0 : Option (Grid 12) := box30300_3_gram59_run0Rows.map Grid.ofRows
private theorem box30300_3_gram59_run0_eq : (box30300_3_gram58_left.bind (run row30300Orientation.signs 12 0xa36131606184a25481548196a195a6858564a95496549154)) = box30300_3_gram59_run0 := by decide +kernel

private theorem box30300_3_gram59_run : box30300_3_gram58_left.bind (run row30300Orientation.signs 12 0xa36131606184a25481548196a195a6858564a95496549154) = box30300_3_gram59_run0 :=
  box30300_3_gram59_run0_eq

private def box30300_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram59_run0 0 0 5 6 (113727527346871) false).map Grid.toRows)
private def box30300_3_gram59_left : Option (Grid 12) := box30300_3_gram59_leftRows.map Grid.ofRows
private theorem box30300_3_gram59_left_eq : splitChild? row30300Orientation.signs box30300_3_gram59_run0 0 0 5 6 (113727527346871) false = box30300_3_gram59_left := by decide +kernel

private def box30300_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram59_run0 0 0 5 6 (113727527346871) true).map Grid.toRows)
private def box30300_3_gram59_right : Option (Grid 12) := box30300_3_gram59_rightRows.map Grid.ofRows
private theorem box30300_3_gram59_right_eq : splitChild? row30300Orientation.signs box30300_3_gram59_run0 0 0 5 6 (113727527346871) true = box30300_3_gram59_right := by decide +kernel

private def box30300_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram59_left.bind (run row30300Orientation.signs 10 0x63525310321053a831a6a685216585646154a652))).map Grid.toRows)
private def box30300_3_gram60_run0 : Option (Grid 12) := box30300_3_gram60_run0Rows.map Grid.ofRows
private theorem box30300_3_gram60_run0_eq : (box30300_3_gram59_left.bind (run row30300Orientation.signs 10 0x63525310321053a831a6a685216585646154a652)) = box30300_3_gram60_run0 := by decide +kernel

private theorem box30300_3_gram60_run : box30300_3_gram59_left.bind (run row30300Orientation.signs 10 0x63525310321053a831a6a685216585646154a652) = box30300_3_gram60_run0 :=
  box30300_3_gram60_run0_eq

def box30300_3_gram60 : Tree 12 := .close 10 0x63525310321053a831a6a685216585646154a652
private theorem box30300_3_gram60_checked : box30300_3_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram60_run (by decide +kernel)

private def box30300_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram59_right.bind (run row30300Orientation.signs 32 0xb3a7ba85a36585a3ba73b361a36153616351b5315360312063a853a832a85398b3a731a6a2652165b1946154a36193615061316093b8a685b4658265b1656194ba6498648564a65496546052b5615061))).map Grid.toRows)
private def box30300_3_gram61_run0 : Option (Grid 12) := box30300_3_gram61_run0Rows.map Grid.ofRows
private theorem box30300_3_gram61_run0_eq : (box30300_3_gram59_right.bind (run row30300Orientation.signs 32 0xb3a7ba85a36585a3ba73b361a36153616351b5315360312063a853a832a85398b3a731a6a2652165b1946154a36193615061316093b8a685b4658265b1656194ba6498648564a65496546052b5615061)) = box30300_3_gram61_run0 := by decide +kernel

private def box30300_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram61_run0.bind (run row30300Orientation.signs 8 0xb3a7ba85a36585a3ba73b361a3615361))).map Grid.toRows)
private def box30300_3_gram61_run32 : Option (Grid 12) := box30300_3_gram61_run32Rows.map Grid.ofRows
private theorem box30300_3_gram61_run32_eq : (box30300_3_gram61_run0.bind (run row30300Orientation.signs 8 0xb3a7ba85a36585a3ba73b361a3615361)) = box30300_3_gram61_run32 := by decide +kernel

private theorem box30300_3_gram61_run : box30300_3_gram59_right.bind (run row30300Orientation.signs 40 0xb3a7ba85a36585a3ba73b361a36153616351b5315360312063a853a832a85398b3a731a6a2652165b1946154a36193615061316093b8a685b4658265b1656194ba6498648564a65496546052b5615061) = box30300_3_gram61_run32 :=
  run_from_eq row30300Orientation.signs 32 8 0xb3a7ba85a36585a3ba73b361a36153616351b5315360312063a853a832a85398b3a731a6a2652165b1946154a36193615061316093b8a685b4658265b1656194ba6498648564a65496546052b5615061 box30300_3_gram61_run0_eq (box30300_3_gram61_run32_eq)

def box30300_3_gram61 : Tree 12 := .close 40 0xb3a7ba85a36585a3ba73b361a36153616351b5315360312063a853a832a85398b3a731a6a2652165b1946154a36193615061316093b8a685b4658265b1656194ba6498648564a65496546052b5615061
private theorem box30300_3_gram61_checked : box30300_3_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram61_run (by decide +kernel)

def box30300_3_gram59 : Tree 12 := .split 12 0xa36131606184a25481548196a195a6858564a95496549154 5 6 (113727527346871) box30300_3_gram60 box30300_3_gram61
private theorem box30300_3_gram59_checked : box30300_3_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram59_run box30300_3_gram59_left_eq box30300_3_gram59_right_eq box30300_3_gram60_checked box30300_3_gram61_checked

private def box30300_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram58_right.bind (run row30300Orientation.signs 6 0xb3618196b194a65496549154))).map Grid.toRows)
private def box30300_3_gram62_run0 : Option (Grid 12) := box30300_3_gram62_run0Rows.map Grid.ofRows
private theorem box30300_3_gram62_run0_eq : (box30300_3_gram58_right.bind (run row30300Orientation.signs 6 0xb3618196b194a65496549154)) = box30300_3_gram62_run0 := by decide +kernel

private theorem box30300_3_gram62_run : box30300_3_gram58_right.bind (run row30300Orientation.signs 6 0xb3618196b194a65496549154) = box30300_3_gram62_run0 :=
  box30300_3_gram62_run0_eq

private def box30300_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram62_run0 0 0 5 6 (113727527346871) false).map Grid.toRows)
private def box30300_3_gram62_left : Option (Grid 12) := box30300_3_gram62_leftRows.map Grid.ofRows
private theorem box30300_3_gram62_left_eq : splitChild? row30300Orientation.signs box30300_3_gram62_run0 0 0 5 6 (113727527346871) false = box30300_3_gram62_left := by decide +kernel

private def box30300_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram62_run0 0 0 5 6 (113727527346871) true).map Grid.toRows)
private def box30300_3_gram62_right : Option (Grid 12) := box30300_3_gram62_rightRows.map Grid.ofRows
private theorem box30300_3_gram62_right_eq : splitChild? row30300Orientation.signs box30300_3_gram62_run0 0 0 5 6 (113727527346871) true = box30300_3_gram62_right := by decide +kernel

private def box30300_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram62_left.bind (run row30300Orientation.signs 29 0x63a5a685856353626352321063a83165a65353626352321031655361316053a853986052a36193615061316093b82165615461848154a6858564))).map Grid.toRows)
private def box30300_3_gram63_run0 : Option (Grid 12) := box30300_3_gram63_run0Rows.map Grid.ofRows
private theorem box30300_3_gram63_run0_eq : (box30300_3_gram62_left.bind (run row30300Orientation.signs 29 0x63a5a685856353626352321063a83165a65353626352321031655361316053a853986052a36193615061316093b82165615461848154a6858564)) = box30300_3_gram63_run0 := by decide +kernel

private theorem box30300_3_gram63_run : box30300_3_gram62_left.bind (run row30300Orientation.signs 29 0x63a5a685856353626352321063a83165a65353626352321031655361316053a853986052a36193615061316093b82165615461848154a6858564) = box30300_3_gram63_run0 :=
  box30300_3_gram63_run0_eq

def box30300_3_gram63 : Tree 12 := .close 29 0x63a5a685856353626352321063a83165a65353626352321031655361316053a853986052a36193615061316093b82165615461848154a6858564
private theorem box30300_3_gram63_checked : box30300_3_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram62_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram63_run (by decide +kernel)

private def box30300_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram62_right.bind (run row30300Orientation.signs 30 0xa3615361536053a853415021316042b6b2652165b594618481544392ba61a3619361316096b8b29885b693b6b465826598648564a654965460525061))).map Grid.toRows)
private def box30300_3_gram64_run0 : Option (Grid 12) := box30300_3_gram64_run0Rows.map Grid.ofRows
private theorem box30300_3_gram64_run0_eq : (box30300_3_gram62_right.bind (run row30300Orientation.signs 30 0xa3615361536053a853415021316042b6b2652165b594618481544392ba61a3619361316096b8b29885b693b6b465826598648564a654965460525061)) = box30300_3_gram64_run0 := by decide +kernel

private theorem box30300_3_gram64_run : box30300_3_gram62_right.bind (run row30300Orientation.signs 30 0xa3615361536053a853415021316042b6b2652165b594618481544392ba61a3619361316096b8b29885b693b6b465826598648564a654965460525061) = box30300_3_gram64_run0 :=
  box30300_3_gram64_run0_eq

private def box30300_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram64_run0 0 0 4 5 (81603608209942) false).map Grid.toRows)
private def box30300_3_gram64_left : Option (Grid 12) := box30300_3_gram64_leftRows.map Grid.ofRows
private theorem box30300_3_gram64_left_eq : splitChild? row30300Orientation.signs box30300_3_gram64_run0 0 0 4 5 (81603608209942) false = box30300_3_gram64_left := by decide +kernel

private def box30300_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram64_run0 0 0 4 5 (81603608209942) true).map Grid.toRows)
private def box30300_3_gram64_right : Option (Grid 12) := box30300_3_gram64_rightRows.map Grid.ofRows
private theorem box30300_3_gram64_right_eq : splitChild? row30300Orientation.signs box30300_3_gram64_run0 0 0 4 5 (81603608209942) true = box30300_3_gram64_right := by decide +kernel

private def box30300_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram64_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385316592548154a3615361312075ba63a853a832a8a195a68582652165b59498648564a9549654a25491546154))).map Grid.toRows)
private def box30300_3_gram65_run0 : Option (Grid 12) := box30300_3_gram65_run0Rows.map Grid.ofRows
private theorem box30300_3_gram65_run0_eq : (box30300_3_gram64_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385316592548154a3615361312075ba63a853a832a8a195a68582652165b59498648564a9549654a25491546154)) = box30300_3_gram65_run0 := by decide +kernel

private theorem box30300_3_gram65_run : box30300_3_gram64_left.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b385316592548154a3615361312075ba63a853a832a8a195a68582652165b59498648564a9549654a25491546154) = box30300_3_gram65_run0 :=
  box30300_3_gram65_run0_eq

def box30300_3_gram65 : Tree 12 := .close 32 0x93212130312032103298319893b7b3a797b5b385316592548154a3615361312075ba63a853a832a8a195a68582652165b59498648564a9549654a25491546154
private theorem box30300_3_gram65_checked : box30300_3_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram64_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram65_run (by decide +kernel)

private def box30300_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram64_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385216575a4b59461849854925481543154a36193615341316075ba63a8a195a6854385b465746582656184b5648564a954a65491548154))).map Grid.toRows)
private def box30300_3_gram66_run0 : Option (Grid 12) := box30300_3_gram66_run0Rows.map Grid.ofRows
private theorem box30300_3_gram66_run0_eq : (box30300_3_gram64_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a797b5b385216575a4b59461849854925481543154a36193615341316075ba63a8a195a6854385b465746582656184b5648564a954a65491548154)) = box30300_3_gram66_run0 := by decide +kernel

private def box30300_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram66_run0.bind (run row30300Orientation.signs 2 0x32103298))).map Grid.toRows)
private def box30300_3_gram66_run32 : Option (Grid 12) := box30300_3_gram66_run32Rows.map Grid.ofRows
private theorem box30300_3_gram66_run32_eq : (box30300_3_gram66_run0.bind (run row30300Orientation.signs 2 0x32103298)) = box30300_3_gram66_run32 := by decide +kernel

private theorem box30300_3_gram66_run : box30300_3_gram64_right.bind (run row30300Orientation.signs 34 0x32103298319893b7b3a797b5b385216575a4b59461849854925481543154a36193615341316075ba63a8a195a6854385b465746582656184b5648564a954a65491548154) = box30300_3_gram66_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x32103298319893b7b3a797b5b385216575a4b59461849854925481543154a36193615341316075ba63a8a195a6854385b465746582656184b5648564a954a65491548154 box30300_3_gram66_run0_eq (box30300_3_gram66_run32_eq)

def box30300_3_gram66 : Tree 12 := .close 34 0x32103298319893b7b3a797b5b385216575a4b59461849854925481543154a36193615341316075ba63a8a195a6854385b465746582656184b5648564a954a65491548154
private theorem box30300_3_gram66_checked : box30300_3_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram66_run (by decide +kernel)

def box30300_3_gram64 : Tree 12 := .split 30 0xa3615361536053a853415021316042b6b2652165b594618481544392ba61a3619361316096b8b29885b693b6b465826598648564a654965460525061 4 5 (81603608209942) box30300_3_gram65 box30300_3_gram66
private theorem box30300_3_gram64_checked : box30300_3_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram64_run box30300_3_gram64_left_eq box30300_3_gram64_right_eq box30300_3_gram65_checked box30300_3_gram66_checked

def box30300_3_gram62 : Tree 12 := .split 6 0xb3618196b194a65496549154 5 6 (113727527346871) box30300_3_gram63 box30300_3_gram64
private theorem box30300_3_gram62_checked : box30300_3_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram58_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram62_run box30300_3_gram62_left_eq box30300_3_gram62_right_eq box30300_3_gram63_checked box30300_3_gram64_checked

def box30300_3_gram58 : Tree 12 := .split 0 0x0 4 5 (75714940659642) box30300_3_gram59 box30300_3_gram62
private theorem box30300_3_gram58_checked : box30300_3_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram58_run box30300_3_gram58_left_eq box30300_3_gram58_right_eq box30300_3_gram59_checked box30300_3_gram62_checked

private def box30300_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram57_right.bind (run row30300Orientation.signs 32 0x75ba50636052ba619061405131605063605290635063605250636052b5615341316050634392605253a85398a36193615061316096b893b8b1946184b8648154b36185b68196b465b1658564a654965460525061))).map Grid.toRows)
private def box30300_3_gram67_run0 : Option (Grid 12) := box30300_3_gram67_run0Rows.map Grid.ofRows
private theorem box30300_3_gram67_run0_eq : (box30300_3_gram57_right.bind (run row30300Orientation.signs 32 0x75ba50636052ba619061405131605063605290635063605250636052b5615341316050634392605253a85398a36193615061316096b893b8b1946184b8648154b36185b68196b465b1658564a654965460525061)) = box30300_3_gram67_run0 := by decide +kernel

private def box30300_3_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram67_run0.bind (run row30300Orientation.signs 10 0x75ba50636052ba61906140513160506360529063))).map Grid.toRows)
private def box30300_3_gram67_run32 : Option (Grid 12) := box30300_3_gram67_run32Rows.map Grid.ofRows
private theorem box30300_3_gram67_run32_eq : (box30300_3_gram67_run0.bind (run row30300Orientation.signs 10 0x75ba50636052ba61906140513160506360529063)) = box30300_3_gram67_run32 := by decide +kernel

private theorem box30300_3_gram67_run : box30300_3_gram57_right.bind (run row30300Orientation.signs 42 0x75ba50636052ba619061405131605063605290635063605250636052b5615341316050634392605253a85398a36193615061316096b893b8b1946184b8648154b36185b68196b465b1658564a654965460525061) = box30300_3_gram67_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0x75ba50636052ba619061405131605063605290635063605250636052b5615341316050634392605253a85398a36193615061316096b893b8b1946184b8648154b36185b68196b465b1658564a654965460525061 box30300_3_gram67_run0_eq (box30300_3_gram67_run32_eq)

private def box30300_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram67_run32 0 0 4 5 (75714940659642) false).map Grid.toRows)
private def box30300_3_gram67_left : Option (Grid 12) := box30300_3_gram67_leftRows.map Grid.ofRows
private theorem box30300_3_gram67_left_eq : splitChild? row30300Orientation.signs box30300_3_gram67_run32 0 0 4 5 (75714940659642) false = box30300_3_gram67_left := by decide +kernel

private def box30300_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram67_run32 0 0 4 5 (75714940659642) true).map Grid.toRows)
private def box30300_3_gram67_right : Option (Grid 12) := box30300_3_gram67_rightRows.map Grid.ofRows
private theorem box30300_3_gram67_right_eq : splitChild? row30300Orientation.signs box30300_3_gram67_run32 0 0 4 5 (75714940659642) true = box30300_3_gram67_right := by decide +kernel

private def box30300_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram67_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b5326561847083605276a1b561b361a361936190615341a631316096b853a8b3a78196809671a5a195a685618498648564ba54a9549654a35491548154506360529061534131604310))).map Grid.toRows)
private def box30300_3_gram68_run0 : Option (Grid 12) := box30300_3_gram68_run0Rows.map Grid.ofRows
private theorem box30300_3_gram68_run0_eq : (box30300_3_gram67_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b5326561847083605276a1b561b361a361936190615341a631316096b853a8b3a78196809671a5a195a685618498648564ba54a9549654a35491548154506360529061534131604310)) = box30300_3_gram68_run0 := by decide +kernel

private def box30300_3_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram68_run0.bind (run row30300Orientation.signs 20 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b53265618470836052))).map Grid.toRows)
private def box30300_3_gram68_run32 : Option (Grid 12) := box30300_3_gram68_run32Rows.map Grid.ofRows
private theorem box30300_3_gram68_run32_eq : (box30300_3_gram68_run0.bind (run row30300Orientation.signs 20 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b53265618470836052)) = box30300_3_gram68_run32 := by decide +kernel

private theorem box30300_3_gram68_run : box30300_3_gram67_left.bind (run row30300Orientation.signs 52 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b5326561847083605276a1b561b361a361936190615341a631316096b853a8b3a78196809671a5a195a685618498648564ba54a9549654a35491548154506360529061534131604310) = box30300_3_gram68_run32 :=
  run_from_eq row30300Orientation.signs 32 20 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b5326561847083605276a1b561b361a361936190615341a631316096b853a8b3a78196809671a5a195a685618498648564ba54a9549654a35491548154506360529061534131604310 box30300_3_gram68_run0_eq (box30300_3_gram68_run32_eq)

def box30300_3_gram68 : Tree 12 := .close 52 0x93b7b3a7a35443929361b35153419760316043b963a893b7b3a7709697b531b5326561847083605276a1b561b361a361936190615341a631316096b853a8b3a78196809671a5a195a685618498648564ba54a9549654a35491548154506360529061534131604310
private theorem box30300_3_gram68_checked : box30300_3_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram67_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram68_run (by decide +kernel)

private def box30300_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram67_right.bind (run row30300Orientation.signs 9 0x93b7b3a797b5ba85b385b564856453419360))).map Grid.toRows)
private def box30300_3_gram69_run0 : Option (Grid 12) := box30300_3_gram69_run0Rows.map Grid.ofRows
private theorem box30300_3_gram69_run0_eq : (box30300_3_gram67_right.bind (run row30300Orientation.signs 9 0x93b7b3a797b5ba85b385b564856453419360)) = box30300_3_gram69_run0 := by decide +kernel

private theorem box30300_3_gram69_run : box30300_3_gram67_right.bind (run row30300Orientation.signs 9 0x93b7b3a797b5ba85b385b564856453419360) = box30300_3_gram69_run0 :=
  box30300_3_gram69_run0_eq

def box30300_3_gram69 : Tree 12 := .close 9 0x93b7b3a797b5ba85b385b564856453419360
private theorem box30300_3_gram69_checked : box30300_3_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram69_run (by decide +kernel)

def box30300_3_gram67 : Tree 12 := .split 42 0x75ba50636052ba619061405131605063605290635063605250636052b5615341316050634392605253a85398a36193615061316096b893b8b1946184b8648154b36185b68196b465b1658564a654965460525061 4 5 (75714940659642) box30300_3_gram68 box30300_3_gram69
private theorem box30300_3_gram67_checked : box30300_3_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram67_run box30300_3_gram67_left_eq box30300_3_gram67_right_eq box30300_3_gram68_checked box30300_3_gram69_checked

def box30300_3_gram57 : Tree 12 := .split 6 0x316031202154a94121949154 5 6 (122209320639905) box30300_3_gram58 box30300_3_gram67
private theorem box30300_3_gram57_checked : box30300_3_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram57_run box30300_3_gram57_left_eq box30300_3_gram57_right_eq box30300_3_gram58_checked box30300_3_gram67_checked

private def box30300_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram56_right.bind (run row30300Orientation.signs 15 0x96b8986496b8986496b8b594b194b8649864b4652194a6549654a2549154))).map Grid.toRows)
private def box30300_3_gram70_run0 : Option (Grid 12) := box30300_3_gram70_run0Rows.map Grid.ofRows
private theorem box30300_3_gram70_run0_eq : (box30300_3_gram56_right.bind (run row30300Orientation.signs 15 0x96b8986496b8986496b8b594b194b8649864b4652194a6549654a2549154)) = box30300_3_gram70_run0 := by decide +kernel

private theorem box30300_3_gram70_run : box30300_3_gram56_right.bind (run row30300Orientation.signs 15 0x96b8986496b8986496b8b594b194b8649864b4652194a6549654a2549154) = box30300_3_gram70_run0 :=
  box30300_3_gram70_run0_eq

private def box30300_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram70_run0 0 0 5 6 (122209320639905) false).map Grid.toRows)
private def box30300_3_gram70_left : Option (Grid 12) := box30300_3_gram70_leftRows.map Grid.ofRows
private theorem box30300_3_gram70_left_eq : splitChild? row30300Orientation.signs box30300_3_gram70_run0 0 0 5 6 (122209320639905) false = box30300_3_gram70_left := by decide +kernel

private def box30300_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram70_run0 0 0 5 6 (122209320639905) true).map Grid.toRows)
private def box30300_3_gram70_right : Option (Grid 12) := box30300_3_gram70_rightRows.map Grid.ofRows
private theorem box30300_3_gram70_right_eq : splitChild? row30300Orientation.signs box30300_3_gram70_run0 0 0 5 6 (122209320639905) true = box30300_3_gram70_right := by decide +kernel

private def box30300_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram70_left.bind (run row30300Orientation.signs 13 0x75baa6b1ba61a195a942a265a6b193b8b36131603120b1652165))).map Grid.toRows)
private def box30300_3_gram71_run0 : Option (Grid 12) := box30300_3_gram71_run0Rows.map Grid.ofRows
private theorem box30300_3_gram71_run0_eq : (box30300_3_gram70_left.bind (run row30300Orientation.signs 13 0x75baa6b1ba61a195a942a265a6b193b8b36131603120b1652165)) = box30300_3_gram71_run0 := by decide +kernel

private theorem box30300_3_gram71_run : box30300_3_gram70_left.bind (run row30300Orientation.signs 13 0x75baa6b1ba61a195a942a265a6b193b8b36131603120b1652165) = box30300_3_gram71_run0 :=
  box30300_3_gram71_run0_eq

private def box30300_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram71_run0 0 0 4 5 (99269610860842) false).map Grid.toRows)
private def box30300_3_gram71_left : Option (Grid 12) := box30300_3_gram71_leftRows.map Grid.ofRows
private theorem box30300_3_gram71_left_eq : splitChild? row30300Orientation.signs box30300_3_gram71_run0 0 0 4 5 (99269610860842) false = box30300_3_gram71_left := by decide +kernel

private def box30300_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram71_run0 0 0 4 5 (99269610860842) true).map Grid.toRows)
private def box30300_3_gram71_right : Option (Grid 12) := box30300_3_gram71_rightRows.map Grid.ofRows
private theorem box30300_3_gram71_right_eq : splitChild? row30300Orientation.signs box30300_3_gram71_run0 0 0 4 5 (99269610860842) true = box30300_3_gram71_right := by decide +kernel

private def box30300_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram71_left.bind (run row30300Orientation.signs 32 0x319693b7b3a7b361a361319693b7b3a7b361a361316096b863a897b5216598646052a6b1a3615061316075ba96b861849864ba618196a195b594b194a954965491548154))).map Grid.toRows)
private def box30300_3_gram72_run0 : Option (Grid 12) := box30300_3_gram72_run0Rows.map Grid.ofRows
private theorem box30300_3_gram72_run0_eq : (box30300_3_gram71_left.bind (run row30300Orientation.signs 32 0x319693b7b3a7b361a361319693b7b3a7b361a361316096b863a897b5216598646052a6b1a3615061316075ba96b861849864ba618196a195b594b194a954965491548154)) = box30300_3_gram72_run0 := by decide +kernel

private def box30300_3_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram72_run0.bind (run row30300Orientation.signs 2 0x319693b7))).map Grid.toRows)
private def box30300_3_gram72_run32 : Option (Grid 12) := box30300_3_gram72_run32Rows.map Grid.ofRows
private theorem box30300_3_gram72_run32_eq : (box30300_3_gram72_run0.bind (run row30300Orientation.signs 2 0x319693b7)) = box30300_3_gram72_run32 := by decide +kernel

private theorem box30300_3_gram72_run : box30300_3_gram71_left.bind (run row30300Orientation.signs 34 0x319693b7b3a7b361a361319693b7b3a7b361a361316096b863a897b5216598646052a6b1a3615061316075ba96b861849864ba618196a195b594b194a954965491548154) = box30300_3_gram72_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x319693b7b3a7b361a361319693b7b3a7b361a361316096b863a897b5216598646052a6b1a3615061316075ba96b861849864ba618196a195b594b194a954965491548154 box30300_3_gram72_run0_eq (box30300_3_gram72_run32_eq)

private def box30300_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram72_run32 0 0 5 6 (113727527346871) false).map Grid.toRows)
private def box30300_3_gram72_left : Option (Grid 12) := box30300_3_gram72_leftRows.map Grid.ofRows
private theorem box30300_3_gram72_left_eq : splitChild? row30300Orientation.signs box30300_3_gram72_run32 0 0 5 6 (113727527346871) false = box30300_3_gram72_left := by decide +kernel

private def box30300_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_3_gram72_run32 0 0 5 6 (113727527346871) true).map Grid.toRows)
private def box30300_3_gram72_right : Option (Grid 12) := box30300_3_gram72_rightRows.map Grid.ofRows
private theorem box30300_3_gram72_right_eq : splitChild? row30300Orientation.signs box30300_3_gram72_run32 0 0 5 6 (113727527346871) true = box30300_3_gram72_right := by decide +kernel

private def box30300_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram72_left.bind (run row30300Orientation.signs 32 0x93b7b3a797b593a5a36575a453a4935474a343825362a34293613210319693b7b3a7a36521656184815443825362321053b774654365a2658265216585645362b3613210))).map Grid.toRows)
private def box30300_3_gram73_run0 : Option (Grid 12) := box30300_3_gram73_run0Rows.map Grid.ofRows
private theorem box30300_3_gram73_run0_eq : (box30300_3_gram72_left.bind (run row30300Orientation.signs 32 0x93b7b3a797b593a5a36575a453a4935474a343825362a34293613210319693b7b3a7a36521656184815443825362321053b774654365a2658265216585645362b3613210)) = box30300_3_gram73_run0 := by decide +kernel

private def box30300_3_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram73_run0.bind (run row30300Orientation.signs 2 0x93b7b3a7))).map Grid.toRows)
private def box30300_3_gram73_run32 : Option (Grid 12) := box30300_3_gram73_run32Rows.map Grid.ofRows
private theorem box30300_3_gram73_run32_eq : (box30300_3_gram73_run0.bind (run row30300Orientation.signs 2 0x93b7b3a7)) = box30300_3_gram73_run32 := by decide +kernel

private theorem box30300_3_gram73_run : box30300_3_gram72_left.bind (run row30300Orientation.signs 34 0x93b7b3a797b593a5a36575a453a4935474a343825362a34293613210319693b7b3a7a36521656184815443825362321053b774654365a2658265216585645362b3613210) = box30300_3_gram73_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x93b7b3a797b593a5a36575a453a4935474a343825362a34293613210319693b7b3a7a36521656184815443825362321053b774654365a2658265216585645362b3613210 box30300_3_gram73_run0_eq (box30300_3_gram73_run32_eq)

def box30300_3_gram73 : Tree 12 := .close 34 0x93b7b3a797b593a5a36575a453a4935474a343825362a34293613210319693b7b3a7a36521656184815443825362321053b774654365a2658265216585645362b3613210
private theorem box30300_3_gram73_checked : box30300_3_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box30300_3_gram73_run (by decide +kernel)

private def box30300_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram72_right.bind (run row30300Orientation.signs 22 0x92319321213031203210329893b7b3a7319697b5b3859285a365826521659864b56485645364965453623210))).map Grid.toRows)
private def box30300_3_gram74_run0 : Option (Grid 12) := box30300_3_gram74_run0Rows.map Grid.ofRows
private theorem box30300_3_gram74_run0_eq : (box30300_3_gram72_right.bind (run row30300Orientation.signs 22 0x92319321213031203210329893b7b3a7319697b5b3859285a365826521659864b56485645364965453623210)) = box30300_3_gram74_run0 := by decide +kernel

private theorem box30300_3_gram74_run : box30300_3_gram72_right.bind (run row30300Orientation.signs 22 0x92319321213031203210329893b7b3a7319697b5b3859285a365826521659864b56485645364965453623210) = box30300_3_gram74_run0 :=
  box30300_3_gram74_run0_eq

def box30300_3_gram74 : Tree 12 := .close 22 0x92319321213031203210329893b7b3a7319697b5b3859285a365826521659864b56485645364965453623210
private theorem box30300_3_gram74_checked : box30300_3_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram72_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram74_run (by decide +kernel)

def box30300_3_gram72 : Tree 12 := .split 34 0x319693b7b3a7b361a361319693b7b3a7b361a361316096b863a897b5216598646052a6b1a3615061316075ba96b861849864ba618196a195b594b194a954965491548154 5 6 (113727527346871) box30300_3_gram73 box30300_3_gram74
private theorem box30300_3_gram72_checked : box30300_3_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram72_run box30300_3_gram72_left_eq box30300_3_gram72_right_eq box30300_3_gram73_checked box30300_3_gram74_checked

private def box30300_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram71_right.bind (run row30300Orientation.signs 27 0x63919631312063a8329893b721b68296a37697b561b5b385b2859285b8658265b1652165b19461949864b56485645364a65496549154))).map Grid.toRows)
private def box30300_3_gram75_run0 : Option (Grid 12) := box30300_3_gram75_run0Rows.map Grid.ofRows
private theorem box30300_3_gram75_run0_eq : (box30300_3_gram71_right.bind (run row30300Orientation.signs 27 0x63919631312063a8329893b721b68296a37697b561b5b385b2859285b8658265b1652165b19461949864b56485645364a65496549154)) = box30300_3_gram75_run0 := by decide +kernel

private theorem box30300_3_gram75_run : box30300_3_gram71_right.bind (run row30300Orientation.signs 27 0x63919631312063a8329893b721b68296a37697b561b5b385b2859285b8658265b1652165b19461949864b56485645364a65496549154) = box30300_3_gram75_run0 :=
  box30300_3_gram75_run0_eq

def box30300_3_gram75 : Tree 12 := .close 27 0x63919631312063a8329893b721b68296a37697b561b5b385b2859285b8658265b1652165b19461949864b56485645364a65496549154
private theorem box30300_3_gram75_checked : box30300_3_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram75_run (by decide +kernel)

def box30300_3_gram71 : Tree 12 := .split 13 0x75baa6b1ba61a195a942a265a6b193b8b36131603120b1652165 4 5 (99269610860842) box30300_3_gram72 box30300_3_gram75
private theorem box30300_3_gram71_checked : box30300_3_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram71_run box30300_3_gram71_left_eq box30300_3_gram71_right_eq box30300_3_gram72_checked box30300_3_gram75_checked

private def box30300_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram70_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_3_gram76_run0 : Option (Grid 12) := box30300_3_gram76_run0Rows.map Grid.ofRows
private theorem box30300_3_gram76_run0_eq : (box30300_3_gram70_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_3_gram76_run0 := by decide +kernel

private theorem box30300_3_gram76_run : box30300_3_gram70_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_3_gram76_run0 :=
  box30300_3_gram76_run0_eq

def box30300_3_gram76 : Tree 12 := .close 1 0x6054
private theorem box30300_3_gram76_checked : box30300_3_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram76_run (by decide +kernel)

def box30300_3_gram70 : Tree 12 := .split 15 0x96b8986496b8986496b8b594b194b8649864b4652194a6549654a2549154 5 6 (122209320639905) box30300_3_gram71 box30300_3_gram76
private theorem box30300_3_gram70_checked : box30300_3_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram70_run box30300_3_gram70_left_eq box30300_3_gram70_right_eq box30300_3_gram71_checked box30300_3_gram76_checked

def box30300_3_gram56 : Tree 12 := .split 0 0x0 4 5 (87492275760242) box30300_3_gram57 box30300_3_gram70
private theorem box30300_3_gram56_checked : box30300_3_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box30300_3_gram56_run box30300_3_gram56_left_eq box30300_3_gram56_right_eq box30300_3_gram57_checked box30300_3_gram70_checked

private def box30300_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_3_gram55_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_3_gram77_run0 : Option (Grid 12) := box30300_3_gram77_run0Rows.map Grid.ofRows
private theorem box30300_3_gram77_run0_eq : (box30300_3_gram55_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_3_gram77_run0 := by decide +kernel

private theorem box30300_3_gram77_run : box30300_3_gram55_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_3_gram77_run0 :=
  box30300_3_gram77_run0_eq

def box30300_3_gram77 : Tree 12 := .close 1 0xb465
private theorem box30300_3_gram77_checked : box30300_3_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box30300_3_gram77_run (by decide +kernel)

def box30300_3_gram55 : Tree 12 := .split 2 0xb194b465 5 6 (139172907225972) box30300_3_gram56 box30300_3_gram77
private theorem box30300_3_gram55_checked : box30300_3_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram49_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram55_run box30300_3_gram55_left_eq box30300_3_gram55_right_eq box30300_3_gram56_checked box30300_3_gram77_checked

def box30300_3_gram49 : Tree 12 := .split 7 0x605265b1b19485b6b465b1655061 4 5 (63937605559042) box30300_3_gram50 box30300_3_gram55
theorem box30300_3_gram49_checked : box30300_3_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_3_gram49_run box30300_3_gram49_left_eq box30300_3_gram49_right_eq box30300_3_gram50_checked box30300_3_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
