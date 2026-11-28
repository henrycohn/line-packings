module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box02.Bounds

/-! # Gram checks for row 30300 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram1_right.bind (run row30300Orientation.signs 1 0x5061))).map Grid.toRows)
private def box30300_2_gram45_run0 : Option (Grid 12) := box30300_2_gram45_run0Rows.map Grid.ofRows
private theorem box30300_2_gram45_run0_eq : (box30300_2_gram1_right.bind (run row30300Orientation.signs 1 0x5061)) = box30300_2_gram45_run0 := by decide +kernel

private theorem box30300_2_gram45_run : box30300_2_gram1_right.bind (run row30300Orientation.signs 1 0x5061) = box30300_2_gram45_run0 :=
  box30300_2_gram45_run0_eq

private def box30300_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram45_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box30300_2_gram45_left : Option (Grid 12) := box30300_2_gram45_leftRows.map Grid.ofRows
private theorem box30300_2_gram45_left_eq : splitChild? row30300Orientation.signs box30300_2_gram45_run0 0 0 4 5 (63039195157742) false = box30300_2_gram45_left := by decide +kernel

private def box30300_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram45_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box30300_2_gram45_right : Option (Grid 12) := box30300_2_gram45_rightRows.map Grid.ofRows
private theorem box30300_2_gram45_right_eq : splitChild? row30300Orientation.signs box30300_2_gram45_run0 0 0 4 5 (63039195157742) true = box30300_2_gram45_right := by decide +kernel

private def box30300_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram45_left.bind (run row30300Orientation.signs 32 0x96b8a195b19461949864a9549654a25491545491915460525491506196b8b49691545491965491545491821081968096619498649654915421545491906196549154549191546052659154919051a941312021949154))).map Grid.toRows)
private def box30300_2_gram46_run0 : Option (Grid 12) := box30300_2_gram46_run0Rows.map Grid.ofRows
private theorem box30300_2_gram46_run0_eq : (box30300_2_gram45_left.bind (run row30300Orientation.signs 32 0x96b8a195b19461949864a9549654a25491545491915460525491506196b8b49691545491965491545491821081968096619498649654915421545491906196549154549191546052659154919051a941312021949154)) = box30300_2_gram46_run0 := by decide +kernel

private def box30300_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram46_run0.bind (run row30300Orientation.signs 11 0x96b8a195b19461949864a9549654a254915454919154))).map Grid.toRows)
private def box30300_2_gram46_run32 : Option (Grid 12) := box30300_2_gram46_run32Rows.map Grid.ofRows
private theorem box30300_2_gram46_run32_eq : (box30300_2_gram46_run0.bind (run row30300Orientation.signs 11 0x96b8a195b19461949864a9549654a254915454919154)) = box30300_2_gram46_run32 := by decide +kernel

private theorem box30300_2_gram46_run : box30300_2_gram45_left.bind (run row30300Orientation.signs 43 0x96b8a195b19461949864a9549654a25491545491915460525491506196b8b49691545491965491545491821081968096619498649654915421545491906196549154549191546052659154919051a941312021949154) = box30300_2_gram46_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x96b8a195b19461949864a9549654a25491545491915460525491506196b8b49691545491965491545491821081968096619498649654915421545491906196549154549191546052659154919051a941312021949154 box30300_2_gram46_run0_eq (box30300_2_gram46_run32_eq)

private def box30300_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram46_run32 0 0 5 6 (136332129376276) false).map Grid.toRows)
private def box30300_2_gram46_left : Option (Grid 12) := box30300_2_gram46_leftRows.map Grid.ofRows
private theorem box30300_2_gram46_left_eq : splitChild? row30300Orientation.signs box30300_2_gram46_run32 0 0 5 6 (136332129376276) false = box30300_2_gram46_left := by decide +kernel

private def box30300_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram46_run32 0 0 5 6 (136332129376276) true).map Grid.toRows)
private def box30300_2_gram46_right : Option (Grid 12) := box30300_2_gram46_rightRows.map Grid.ofRows
private theorem box30300_2_gram46_right_eq : splitChild? row30300Orientation.signs box30300_2_gram46_run32 0 0 5 6 (136332129376276) true = box30300_2_gram46_right := by decide +kernel

private def box30300_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram46_left.bind (run row30300Orientation.signs 32 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654a25491545491b361312032a8b4968296b594b19461849654a2549154815421545491a361316096b8b496819661849864965491548154549185649154a6525491))).map Grid.toRows)
private def box30300_2_gram47_run0 : Option (Grid 12) := box30300_2_gram47_run0Rows.map Grid.ofRows
private theorem box30300_2_gram47_run0_eq : (box30300_2_gram46_left.bind (run row30300Orientation.signs 32 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654a25491545491b361312032a8b4968296b594b19461849654a2549154815421545491a361316096b8b496819661849864965491548154549185649154a6525491)) = box30300_2_gram47_run0 := by decide +kernel

private def box30300_2_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram47_run0.bind (run row30300Orientation.signs 31 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654))).map Grid.toRows)
private def box30300_2_gram47_run32 : Option (Grid 12) := box30300_2_gram47_run32Rows.map Grid.ofRows
private theorem box30300_2_gram47_run32_eq : (box30300_2_gram47_run0.bind (run row30300Orientation.signs 31 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654)) = box30300_2_gram47_run32 := by decide +kernel

private theorem box30300_2_gram47_run : box30300_2_gram46_left.bind (run row30300Orientation.signs 63 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654a25491545491b361312032a8b4968296b594b19461849654a2549154815421545491a361316096b8b496819661849864965491548154549185649154a6525491) = box30300_2_gram47_run32 :=
  run_from_eq row30300Orientation.signs 32 31 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654a25491545491b361312032a8b4968296b594b19461849654a2549154815421545491a361316096b8b496819661849864965491548154549185649154a6525491 box30300_2_gram47_run0_eq (box30300_2_gram47_run32_eq)

def box30300_2_gram47 : Tree 12 := .close 63 0xba31312031ba32a8a3b7b3a7ba73b361a361312032a8a3b7b3a76184ba5421545491b361a361312032a8a3b7b49682968196a195b594b194ba54a9549654a25491545491b361312032a8b4968296b594b19461849654a2549154815421545491a361316096b8b496819661849864965491548154549185649154a6525491
private theorem box30300_2_gram47_checked : box30300_2_gram47.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram47_run (by decide +kernel)

private def box30300_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram46_right.bind (run row30300Orientation.signs 32 0x9531936053603160312065b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba5496549154215453625062605265915491b561b361a3615061502132603160))).map Grid.toRows)
private def box30300_2_gram48_run0 : Option (Grid 12) := box30300_2_gram48_run0Rows.map Grid.ofRows
private theorem box30300_2_gram48_run0_eq : (box30300_2_gram46_right.bind (run row30300Orientation.signs 32 0x9531936053603160312065b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba5496549154215453625062605265915491b561b361a3615061502132603160)) = box30300_2_gram48_run0 := by decide +kernel

private def box30300_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram48_run0.bind (run row30300Orientation.signs 2 0x95319360))).map Grid.toRows)
private def box30300_2_gram48_run32 : Option (Grid 12) := box30300_2_gram48_run32Rows.map Grid.ofRows
private theorem box30300_2_gram48_run32_eq : (box30300_2_gram48_run0.bind (run row30300Orientation.signs 2 0x95319360)) = box30300_2_gram48_run32 := by decide +kernel

private theorem box30300_2_gram48_run : box30300_2_gram46_right.bind (run row30300Orientation.signs 34 0x9531936053603160312065b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba5496549154215453625062605265915491b561b361a3615061502132603160) = box30300_2_gram48_run32 :=
  run_from_eq row30300Orientation.signs 32 2 0x9531936053603160312065b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba5496549154215453625062605265915491b561b361a3615061502132603160 box30300_2_gram48_run0_eq (box30300_2_gram48_run32_eq)

def box30300_2_gram48 : Tree 12 := .close 34 0x9531936053603160312065b853a8329893b7b3a798b685b6b896829697b593b5b5648564ba5496549154215453625062605265915491b561b361a3615061502132603160
private theorem box30300_2_gram48_checked : box30300_2_gram48.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram48_run (by decide +kernel)

def box30300_2_gram46 : Tree 12 := .split 43 0x96b8a195b19461949864a9549654a25491545491915460525491506196b8b49691545491965491545491821081968096619498649654915421545491906196549154549191546052659154919051a941312021949154 5 6 (136332129376276) box30300_2_gram47 box30300_2_gram48
private theorem box30300_2_gram46_checked : box30300_2_gram46.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram46_run box30300_2_gram46_left_eq box30300_2_gram46_right_eq box30300_2_gram47_checked box30300_2_gram48_checked

private def box30300_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram45_right.bind (run row30300Orientation.signs 2 0x60526542))).map Grid.toRows)
private def box30300_2_gram49_run0 : Option (Grid 12) := box30300_2_gram49_run0Rows.map Grid.ofRows
private theorem box30300_2_gram49_run0_eq : (box30300_2_gram45_right.bind (run row30300Orientation.signs 2 0x60526542)) = box30300_2_gram49_run0 := by decide +kernel

private theorem box30300_2_gram49_run : box30300_2_gram45_right.bind (run row30300Orientation.signs 2 0x60526542) = box30300_2_gram49_run0 :=
  box30300_2_gram49_run0_eq

private def box30300_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram49_run0 0 0 5 6 (140239055181218) false).map Grid.toRows)
private def box30300_2_gram49_left : Option (Grid 12) := box30300_2_gram49_leftRows.map Grid.ofRows
private theorem box30300_2_gram49_left_eq : splitChild? row30300Orientation.signs box30300_2_gram49_run0 0 0 5 6 (140239055181218) false = box30300_2_gram49_left := by decide +kernel

private def box30300_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram49_run0 0 0 5 6 (140239055181218) true).map Grid.toRows)
private def box30300_2_gram49_right : Option (Grid 12) := box30300_2_gram49_rightRows.map Grid.ofRows
private theorem box30300_2_gram49_right_eq : splitChild? row30300Orientation.signs box30300_2_gram49_run0 0 0 5 6 (140239055181218) true = box30300_2_gram49_right := by decide +kernel

private theorem box30300_2_gram50_run : box30300_2_gram49_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram49_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram49_left

private def box30300_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram49_left 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box30300_2_gram50_left : Option (Grid 12) := box30300_2_gram50_leftRows.map Grid.ofRows
private theorem box30300_2_gram50_left_eq : splitChild? row30300Orientation.signs box30300_2_gram49_left 0 0 4 5 (86682027774670) false = box30300_2_gram50_left := by decide +kernel

private def box30300_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram49_left 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box30300_2_gram50_right : Option (Grid 12) := box30300_2_gram50_rightRows.map Grid.ofRows
private theorem box30300_2_gram50_right_eq : splitChild? row30300Orientation.signs box30300_2_gram49_left 0 0 4 5 (86682027774670) true = box30300_2_gram50_right := by decide +kernel

private def box30300_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram50_left.bind (run row30300Orientation.signs 7 0x316031202154a9422194a2549154))).map Grid.toRows)
private def box30300_2_gram51_run0 : Option (Grid 12) := box30300_2_gram51_run0Rows.map Grid.ofRows
private theorem box30300_2_gram51_run0_eq : (box30300_2_gram50_left.bind (run row30300Orientation.signs 7 0x316031202154a9422194a2549154)) = box30300_2_gram51_run0 := by decide +kernel

private theorem box30300_2_gram51_run : box30300_2_gram50_left.bind (run row30300Orientation.signs 7 0x316031202154a9422194a2549154) = box30300_2_gram51_run0 :=
  box30300_2_gram51_run0_eq

private def box30300_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram51_run0 0 0 5 6 (122646310535749) false).map Grid.toRows)
private def box30300_2_gram51_left : Option (Grid 12) := box30300_2_gram51_leftRows.map Grid.ofRows
private theorem box30300_2_gram51_left_eq : splitChild? row30300Orientation.signs box30300_2_gram51_run0 0 0 5 6 (122646310535749) false = box30300_2_gram51_left := by decide +kernel

private def box30300_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram51_run0 0 0 5 6 (122646310535749) true).map Grid.toRows)
private def box30300_2_gram51_right : Option (Grid 12) := box30300_2_gram51_rightRows.map Grid.ofRows
private theorem box30300_2_gram51_right_eq : splitChild? row30300Orientation.signs box30300_2_gram51_run0 0 0 5 6 (122646310535749) true = box30300_2_gram51_right := by decide +kernel

private theorem box30300_2_gram52_run : box30300_2_gram51_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram51_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram51_left

private def box30300_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram51_left 0 0 4 5 (74860611466206) false).map Grid.toRows)
private def box30300_2_gram52_left : Option (Grid 12) := box30300_2_gram52_leftRows.map Grid.ofRows
private theorem box30300_2_gram52_left_eq : splitChild? row30300Orientation.signs box30300_2_gram51_left 0 0 4 5 (74860611466206) false = box30300_2_gram52_left := by decide +kernel

private def box30300_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram51_left 0 0 4 5 (74860611466206) true).map Grid.toRows)
private def box30300_2_gram52_right : Option (Grid 12) := box30300_2_gram52_rightRows.map Grid.ofRows
private theorem box30300_2_gram52_right_eq : splitChild? row30300Orientation.signs box30300_2_gram51_left 0 0 4 5 (74860611466206) true = box30300_2_gram52_right := by decide +kernel

private def box30300_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram52_left.bind (run row30300Orientation.signs 6 0xa361a195a6858564a9549154))).map Grid.toRows)
private def box30300_2_gram53_run0 : Option (Grid 12) := box30300_2_gram53_run0Rows.map Grid.ofRows
private theorem box30300_2_gram53_run0_eq : (box30300_2_gram52_left.bind (run row30300Orientation.signs 6 0xa361a195a6858564a9549154)) = box30300_2_gram53_run0 := by decide +kernel

private theorem box30300_2_gram53_run : box30300_2_gram52_left.bind (run row30300Orientation.signs 6 0xa361a195a6858564a9549154) = box30300_2_gram53_run0 :=
  box30300_2_gram53_run0_eq

private def box30300_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram53_run0 0 0 5 6 (113849938213015) false).map Grid.toRows)
private def box30300_2_gram53_left : Option (Grid 12) := box30300_2_gram53_leftRows.map Grid.ofRows
private theorem box30300_2_gram53_left_eq : splitChild? row30300Orientation.signs box30300_2_gram53_run0 0 0 5 6 (113849938213015) false = box30300_2_gram53_left := by decide +kernel

private def box30300_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram53_run0 0 0 5 6 (113849938213015) true).map Grid.toRows)
private def box30300_2_gram53_right : Option (Grid 12) := box30300_2_gram53_rightRows.map Grid.ofRows
private theorem box30300_2_gram53_right_eq : splitChild? row30300Orientation.signs box30300_2_gram53_run0 0 0 5 6 (113849938213015) true = box30300_2_gram53_right := by decide +kernel

private def box30300_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram53_left.bind (run row30300Orientation.signs 9 0x65325310321053a831a6a685216585646154))).map Grid.toRows)
private def box30300_2_gram54_run0 : Option (Grid 12) := box30300_2_gram54_run0Rows.map Grid.ofRows
private theorem box30300_2_gram54_run0_eq : (box30300_2_gram53_left.bind (run row30300Orientation.signs 9 0x65325310321053a831a6a685216585646154)) = box30300_2_gram54_run0 := by decide +kernel

private theorem box30300_2_gram54_run : box30300_2_gram53_left.bind (run row30300Orientation.signs 9 0x65325310321053a831a6a685216585646154) = box30300_2_gram54_run0 :=
  box30300_2_gram54_run0_eq

def box30300_2_gram54 : Tree 12 := .close 9 0x65325310321053a831a6a685216585646154
private theorem box30300_2_gram54_checked : box30300_2_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram53_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram54_run (by decide +kernel)

private def box30300_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram53_right.bind (run row30300Orientation.signs 26 0x205150315321502121303120321053a832a831652165a25461545362a361321053a831a6a68582654265216561948564a6549654))).map Grid.toRows)
private def box30300_2_gram55_run0 : Option (Grid 12) := box30300_2_gram55_run0Rows.map Grid.ofRows
private theorem box30300_2_gram55_run0_eq : (box30300_2_gram53_right.bind (run row30300Orientation.signs 26 0x205150315321502121303120321053a832a831652165a25461545362a361321053a831a6a68582654265216561948564a6549654)) = box30300_2_gram55_run0 := by decide +kernel

private theorem box30300_2_gram55_run : box30300_2_gram53_right.bind (run row30300Orientation.signs 26 0x205150315321502121303120321053a832a831652165a25461545362a361321053a831a6a68582654265216561948564a6549654) = box30300_2_gram55_run0 :=
  box30300_2_gram55_run0_eq

def box30300_2_gram55 : Tree 12 := .close 26 0x205150315321502121303120321053a832a831652165a25461545362a361321053a831a6a68582654265216561948564a6549654
private theorem box30300_2_gram55_checked : box30300_2_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram53_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram55_run (by decide +kernel)

def box30300_2_gram53 : Tree 12 := .split 6 0xa361a195a6858564a9549154 5 6 (113849938213015) box30300_2_gram54 box30300_2_gram55
private theorem box30300_2_gram53_checked : box30300_2_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram52_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram53_run box30300_2_gram53_left_eq box30300_2_gram53_right_eq box30300_2_gram54_checked box30300_2_gram55_checked

private def box30300_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram52_right.bind (run row30300Orientation.signs 8 0x93b8b361b194a195b465a95496549154))).map Grid.toRows)
private def box30300_2_gram56_run0 : Option (Grid 12) := box30300_2_gram56_run0Rows.map Grid.ofRows
private theorem box30300_2_gram56_run0_eq : (box30300_2_gram52_right.bind (run row30300Orientation.signs 8 0x93b8b361b194a195b465a95496549154)) = box30300_2_gram56_run0 := by decide +kernel

private theorem box30300_2_gram56_run : box30300_2_gram52_right.bind (run row30300Orientation.signs 8 0x93b8b361b194a195b465a95496549154) = box30300_2_gram56_run0 :=
  box30300_2_gram56_run0_eq

private def box30300_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram56_run0 0 0 5 6 (113849938213015) false).map Grid.toRows)
private def box30300_2_gram56_left : Option (Grid 12) := box30300_2_gram56_leftRows.map Grid.ofRows
private theorem box30300_2_gram56_left_eq : splitChild? row30300Orientation.signs box30300_2_gram56_run0 0 0 5 6 (113849938213015) false = box30300_2_gram56_left := by decide +kernel

private def box30300_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram56_run0 0 0 5 6 (113849938213015) true).map Grid.toRows)
private def box30300_2_gram56_right : Option (Grid 12) := box30300_2_gram56_rightRows.map Grid.ofRows
private theorem box30300_2_gram56_right_eq : splitChild? row30300Orientation.signs box30300_2_gram56_run0 0 0 5 6 (113849938213015) true = box30300_2_gram56_right := by decide +kernel

private def box30300_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram56_left.bind (run row30300Orientation.signs 22 0xa43243513120321032653165439293615361312053a832a85398a254a3619361316082654265216585646154))).map Grid.toRows)
private def box30300_2_gram57_run0 : Option (Grid 12) := box30300_2_gram57_run0Rows.map Grid.ofRows
private theorem box30300_2_gram57_run0_eq : (box30300_2_gram56_left.bind (run row30300Orientation.signs 22 0xa43243513120321032653165439293615361312053a832a85398a254a3619361316082654265216585646154)) = box30300_2_gram57_run0 := by decide +kernel

private theorem box30300_2_gram57_run : box30300_2_gram56_left.bind (run row30300Orientation.signs 22 0xa43243513120321032653165439293615361312053a832a85398a254a3619361316082654265216585646154) = box30300_2_gram57_run0 :=
  box30300_2_gram57_run0_eq

def box30300_2_gram57 : Tree 12 := .close 22 0xa43243513120321032653165439293615361312053a832a85398a254a3619361316082654265216585646154
private theorem box30300_2_gram57_checked : box30300_2_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram57_run (by decide +kernel)

private def box30300_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram56_right.bind (run row30300Orientation.signs 27 0xa6b1ba61a36153a8539842b6b265b594b194618481544392a6b1a36193613160b29885b68196b4658265b1658564a654965460525061))).map Grid.toRows)
private def box30300_2_gram58_run0 : Option (Grid 12) := box30300_2_gram58_run0Rows.map Grid.ofRows
private theorem box30300_2_gram58_run0_eq : (box30300_2_gram56_right.bind (run row30300Orientation.signs 27 0xa6b1ba61a36153a8539842b6b265b594b194618481544392a6b1a36193613160b29885b68196b4658265b1658564a654965460525061)) = box30300_2_gram58_run0 := by decide +kernel

private theorem box30300_2_gram58_run : box30300_2_gram56_right.bind (run row30300Orientation.signs 27 0xa6b1ba61a36153a8539842b6b265b594b194618481544392a6b1a36193613160b29885b68196b4658265b1658564a654965460525061) = box30300_2_gram58_run0 :=
  box30300_2_gram58_run0_eq

private def box30300_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram58_run0 0 0 4 5 (80771319620438) false).map Grid.toRows)
private def box30300_2_gram58_left : Option (Grid 12) := box30300_2_gram58_leftRows.map Grid.ofRows
private theorem box30300_2_gram58_left_eq : splitChild? row30300Orientation.signs box30300_2_gram58_run0 0 0 4 5 (80771319620438) false = box30300_2_gram58_left := by decide +kernel

private def box30300_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram58_run0 0 0 4 5 (80771319620438) true).map Grid.toRows)
private def box30300_2_gram58_right : Option (Grid 12) := box30300_2_gram58_rightRows.map Grid.ofRows
private theorem box30300_2_gram58_right_eq : splitChild? row30300Orientation.signs box30300_2_gram58_run0 0 0 4 5 (80771319620438) true = box30300_2_gram58_right := by decide +kernel

private def box30300_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram58_left.bind (run row30300Orientation.signs 24 0x93b7b3a7ba61b361a3619361a631312063a832a897b5a195a685826531652165b594b1948564a9549654a25491546154))).map Grid.toRows)
private def box30300_2_gram59_run0 : Option (Grid 12) := box30300_2_gram59_run0Rows.map Grid.ofRows
private theorem box30300_2_gram59_run0_eq : (box30300_2_gram58_left.bind (run row30300Orientation.signs 24 0x93b7b3a7ba61b361a3619361a631312063a832a897b5a195a685826531652165b594b1948564a9549654a25491546154)) = box30300_2_gram59_run0 := by decide +kernel

private theorem box30300_2_gram59_run : box30300_2_gram58_left.bind (run row30300Orientation.signs 24 0x93b7b3a7ba61b361a3619361a631312063a832a897b5a195a685826531652165b594b1948564a9549654a25491546154) = box30300_2_gram59_run0 :=
  box30300_2_gram59_run0_eq

def box30300_2_gram59 : Tree 12 := .close 24 0x93b7b3a7ba61b361a3619361a631312063a832a897b5a195a685826531652165b594b1948564a9549654a25491546154
private theorem box30300_2_gram59_checked : box30300_2_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram59_run (by decide +kernel)

private def box30300_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram58_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b38531652165b5946184986492548154a361936153615341312075ba96b863a853a832a842b6b586a195b865b465b2658265b594618498648564a954a6549654a254915481542154))).map Grid.toRows)
private def box30300_2_gram60_run0 : Option (Grid 12) := box30300_2_gram60_run0Rows.map Grid.ofRows
private theorem box30300_2_gram60_run0_eq : (box30300_2_gram58_right.bind (run row30300Orientation.signs 32 0x93212130312032103298319893b7b3a797b5b38531652165b5946184986492548154a361936153615341312075ba96b863a853a832a842b6b586a195b865b465b2658265b594618498648564a954a6549654a254915481542154)) = box30300_2_gram60_run0 := by decide +kernel

private def box30300_2_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram60_run0.bind (run row30300Orientation.signs 13 0x93212130312032103298319893b7b3a797b5b38531652165b594))).map Grid.toRows)
private def box30300_2_gram60_run32 : Option (Grid 12) := box30300_2_gram60_run32Rows.map Grid.ofRows
private theorem box30300_2_gram60_run32_eq : (box30300_2_gram60_run0.bind (run row30300Orientation.signs 13 0x93212130312032103298319893b7b3a797b5b38531652165b594)) = box30300_2_gram60_run32 := by decide +kernel

private theorem box30300_2_gram60_run : box30300_2_gram58_right.bind (run row30300Orientation.signs 45 0x93212130312032103298319893b7b3a797b5b38531652165b5946184986492548154a361936153615341312075ba96b863a853a832a842b6b586a195b865b465b2658265b594618498648564a954a6549654a254915481542154) = box30300_2_gram60_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x93212130312032103298319893b7b3a797b5b38531652165b5946184986492548154a361936153615341312075ba96b863a853a832a842b6b586a195b865b465b2658265b594618498648564a954a6549654a254915481542154 box30300_2_gram60_run0_eq (box30300_2_gram60_run32_eq)

def box30300_2_gram60 : Tree 12 := .close 45 0x93212130312032103298319893b7b3a797b5b38531652165b5946184986492548154a361936153615341312075ba96b863a853a832a842b6b586a195b865b465b2658265b594618498648564a954a6549654a254915481542154
private theorem box30300_2_gram60_checked : box30300_2_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram60_run (by decide +kernel)

def box30300_2_gram58 : Tree 12 := .split 27 0xa6b1ba61a36153a8539842b6b265b594b194618481544392a6b1a36193613160b29885b68196b4658265b1658564a654965460525061 4 5 (80771319620438) box30300_2_gram59 box30300_2_gram60
private theorem box30300_2_gram58_checked : box30300_2_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram58_run box30300_2_gram58_left_eq box30300_2_gram58_right_eq box30300_2_gram59_checked box30300_2_gram60_checked

def box30300_2_gram56 : Tree 12 := .split 8 0x93b8b361b194a195b465a95496549154 5 6 (113849938213015) box30300_2_gram57 box30300_2_gram58
private theorem box30300_2_gram56_checked : box30300_2_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram56_run box30300_2_gram56_left_eq box30300_2_gram56_right_eq box30300_2_gram57_checked box30300_2_gram58_checked

def box30300_2_gram52 : Tree 12 := .split 0 0x0 4 5 (74860611466206) box30300_2_gram53 box30300_2_gram56
private theorem box30300_2_gram52_checked : box30300_2_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram52_run box30300_2_gram52_left_eq box30300_2_gram52_right_eq box30300_2_gram53_checked box30300_2_gram56_checked

private def box30300_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram51_right.bind (run row30300Orientation.signs 32 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b561618498645063605250636052536050636052506196b893b853a88196b1946184b864986481545362a3613260316096b885b68196b465b165986485649654506260525061))).map Grid.toRows)
private def box30300_2_gram61_run0 : Option (Grid 12) := box30300_2_gram61_run0Rows.map Grid.ofRows
private theorem box30300_2_gram61_run0_eq : (box30300_2_gram51_right.bind (run row30300Orientation.signs 32 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b561618498645063605250636052536050636052506196b893b853a88196b1946184b864986481545362a3613260316096b885b68196b465b165986485649654506260525061)) = box30300_2_gram61_run0 := by decide +kernel

private def box30300_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram61_run0.bind (run row30300Orientation.signs 32 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b56161849864))).map Grid.toRows)
private def box30300_2_gram61_run32 : Option (Grid 12) := box30300_2_gram61_run32Rows.map Grid.ofRows
private theorem box30300_2_gram61_run32_eq : (box30300_2_gram61_run0.bind (run row30300Orientation.signs 32 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b56161849864)) = box30300_2_gram61_run32 := by decide +kernel

private def box30300_2_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram61_run32.bind (run row30300Orientation.signs 32 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a631))).map Grid.toRows)
private def box30300_2_gram61_run64 : Option (Grid 12) := box30300_2_gram61_run64Rows.map Grid.ofRows
private theorem box30300_2_gram61_run64_eq : (box30300_2_gram61_run32.bind (run row30300Orientation.signs 32 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a631)) = box30300_2_gram61_run64 := by decide +kernel

private def box30300_2_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram61_run64.bind (run row30300Orientation.signs 23 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a63197609360))).map Grid.toRows)
private def box30300_2_gram61_run96 : Option (Grid 12) := box30300_2_gram61_run96Rows.map Grid.ofRows
private theorem box30300_2_gram61_run96_eq : (box30300_2_gram61_run64.bind (run row30300Orientation.signs 23 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a63197609360)) = box30300_2_gram61_run96 := by decide +kernel

private theorem box30300_2_gram61_run : box30300_2_gram51_right.bind (run row30300Orientation.signs 119 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b561618498645063605250636052536050636052506196b893b853a88196b1946184b864986481545362a3613260316096b885b68196b465b165986485649654506260525061) = box30300_2_gram61_run96 :=
  run_from_eq row30300Orientation.signs 32 87 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b561618498645063605250636052536050636052506196b893b853a88196b1946184b864986481545362a3613260316096b885b68196b465b165986485649654506260525061 box30300_2_gram61_run0_eq (run_from_eq row30300Orientation.signs 32 55 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b56161849864 box30300_2_gram61_run32_eq (run_from_eq row30300Orientation.signs 32 23 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a631 box30300_2_gram61_run64_eq (box30300_2_gram61_run96_eq)))

private def box30300_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram61_run96 0 0 4 5 (74860611466206) false).map Grid.toRows)
private def box30300_2_gram61_left : Option (Grid 12) := box30300_2_gram61_leftRows.map Grid.ofRows
private theorem box30300_2_gram61_left_eq : splitChild? row30300Orientation.signs box30300_2_gram61_run96 0 0 4 5 (74860611466206) false = box30300_2_gram61_left := by decide +kernel

private def box30300_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram61_run96 0 0 4 5 (74860611466206) true).map Grid.toRows)
private def box30300_2_gram61_right : Option (Grid 12) := box30300_2_gram61_rightRows.map Grid.ofRows
private theorem box30300_2_gram61_right_eq : splitChild? row30300Orientation.signs box30300_2_gram61_run96 0 0 4 5 (74860611466206) true = box30300_2_gram61_right := by decide +kernel

private def box30300_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram61_left.bind (run row30300Orientation.signs 9 0x963063a8a3b793b7b3a7a395ba54a9549654))).map Grid.toRows)
private def box30300_2_gram62_run0 : Option (Grid 12) := box30300_2_gram62_run0Rows.map Grid.ofRows
private theorem box30300_2_gram62_run0_eq : (box30300_2_gram61_left.bind (run row30300Orientation.signs 9 0x963063a8a3b793b7b3a7a395ba54a9549654)) = box30300_2_gram62_run0 := by decide +kernel

private theorem box30300_2_gram62_run : box30300_2_gram61_left.bind (run row30300Orientation.signs 9 0x963063a8a3b793b7b3a7a395ba54a9549654) = box30300_2_gram62_run0 :=
  box30300_2_gram62_run0_eq

def box30300_2_gram62 : Tree 12 := .close 9 0x963063a8a3b793b7b3a7a395ba54a9549654
private theorem box30300_2_gram62_checked : box30300_2_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram62_run (by decide +kernel)

private def box30300_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram61_right.bind (run row30300Orientation.signs 8 0xb3a7ba85b5648564b354a35443515341))).map Grid.toRows)
private def box30300_2_gram63_run0 : Option (Grid 12) := box30300_2_gram63_run0Rows.map Grid.ofRows
private theorem box30300_2_gram63_run0_eq : (box30300_2_gram61_right.bind (run row30300Orientation.signs 8 0xb3a7ba85b5648564b354a35443515341)) = box30300_2_gram63_run0 := by decide +kernel

private theorem box30300_2_gram63_run : box30300_2_gram61_right.bind (run row30300Orientation.signs 8 0xb3a7ba85b5648564b354a35443515341) = box30300_2_gram63_run0 :=
  box30300_2_gram63_run0_eq

def box30300_2_gram63 : Tree 12 := .close 8 0xb3a7ba85b5648564b354a35443515341
private theorem box30300_2_gram63_checked : box30300_2_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram63_run (by decide +kernel)

def box30300_2_gram61 : Tree 12 := .split 119 0x43b993b7b3a73195a365534197609360316043b993b7b3a776a53195a36570836052b36190615341a631976093603160431093b7b3a7809631b576a5a365708350636052b361906140515341a631976031604310b3a7809697b531b576a5a365618470835063605290615341a6313160431096b8b3a78196809631b56184986450636052b361a3619061905140515341316096b8b3a78196506343926052a3619361316050636052b561618498645063605250636052536050636052506196b893b853a88196b1946184b864986481545362a3613260316096b885b68196b465b165986485649654506260525061 4 5 (74860611466206) box30300_2_gram62 box30300_2_gram63
private theorem box30300_2_gram61_checked : box30300_2_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram51_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram61_run box30300_2_gram61_left_eq box30300_2_gram61_right_eq box30300_2_gram62_checked box30300_2_gram63_checked

def box30300_2_gram51 : Tree 12 := .split 7 0x316031202154a9422194a2549154 5 6 (122646310535749) box30300_2_gram52 box30300_2_gram61
private theorem box30300_2_gram51_checked : box30300_2_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram51_run box30300_2_gram51_left_eq box30300_2_gram51_right_eq box30300_2_gram52_checked box30300_2_gram61_checked

private def box30300_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram50_right.bind (run row30300Orientation.signs 9 0x3160312093b8b1942154b4652194a6549154))).map Grid.toRows)
private def box30300_2_gram64_run0 : Option (Grid 12) := box30300_2_gram64_run0Rows.map Grid.ofRows
private theorem box30300_2_gram64_run0_eq : (box30300_2_gram50_right.bind (run row30300Orientation.signs 9 0x3160312093b8b1942154b4652194a6549154)) = box30300_2_gram64_run0 := by decide +kernel

private theorem box30300_2_gram64_run : box30300_2_gram50_right.bind (run row30300Orientation.signs 9 0x3160312093b8b1942154b4652194a6549154) = box30300_2_gram64_run0 :=
  box30300_2_gram64_run0_eq

private def box30300_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram64_run0 0 0 5 6 (122646310535749) false).map Grid.toRows)
private def box30300_2_gram64_left : Option (Grid 12) := box30300_2_gram64_leftRows.map Grid.ofRows
private theorem box30300_2_gram64_left_eq : splitChild? row30300Orientation.signs box30300_2_gram64_run0 0 0 5 6 (122646310535749) false = box30300_2_gram64_left := by decide +kernel

private def box30300_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram64_run0 0 0 5 6 (122646310535749) true).map Grid.toRows)
private def box30300_2_gram64_right : Option (Grid 12) := box30300_2_gram64_rightRows.map Grid.ofRows
private theorem box30300_2_gram64_right_eq : splitChild? row30300Orientation.signs box30300_2_gram64_run0 0 0 5 6 (122646310535749) true = box30300_2_gram64_right := by decide +kernel

private def box30300_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram64_left.bind (run row30300Orientation.signs 3 0xa942b361a265))).map Grid.toRows)
private def box30300_2_gram65_run0 : Option (Grid 12) := box30300_2_gram65_run0Rows.map Grid.ofRows
private theorem box30300_2_gram65_run0_eq : (box30300_2_gram64_left.bind (run row30300Orientation.signs 3 0xa942b361a265)) = box30300_2_gram65_run0 := by decide +kernel

private theorem box30300_2_gram65_run : box30300_2_gram64_left.bind (run row30300Orientation.signs 3 0xa942b361a265) = box30300_2_gram65_run0 :=
  box30300_2_gram65_run0_eq

private def box30300_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram65_run0 0 0 4 5 (98503444083134) false).map Grid.toRows)
private def box30300_2_gram65_left : Option (Grid 12) := box30300_2_gram65_leftRows.map Grid.ofRows
private theorem box30300_2_gram65_left_eq : splitChild? row30300Orientation.signs box30300_2_gram65_run0 0 0 4 5 (98503444083134) false = box30300_2_gram65_left := by decide +kernel

private def box30300_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram65_run0 0 0 4 5 (98503444083134) true).map Grid.toRows)
private def box30300_2_gram65_right : Option (Grid 12) := box30300_2_gram65_rightRows.map Grid.ofRows
private theorem box30300_2_gram65_right_eq : splitChild? row30300Orientation.signs box30300_2_gram65_run0 0 0 4 5 (98503444083134) true = box30300_2_gram65_right := by decide +kernel

private def box30300_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram65_left.bind (run row30300Orientation.signs 22 0x93b7b3a7b361a361316075ba63a86052ba61a36150616184a6b1819697b5a195b594b194a954965491548154))).map Grid.toRows)
private def box30300_2_gram66_run0 : Option (Grid 12) := box30300_2_gram66_run0Rows.map Grid.ofRows
private theorem box30300_2_gram66_run0_eq : (box30300_2_gram65_left.bind (run row30300Orientation.signs 22 0x93b7b3a7b361a361316075ba63a86052ba61a36150616184a6b1819697b5a195b594b194a954965491548154)) = box30300_2_gram66_run0 := by decide +kernel

private theorem box30300_2_gram66_run : box30300_2_gram65_left.bind (run row30300Orientation.signs 22 0x93b7b3a7b361a361316075ba63a86052ba61a36150616184a6b1819697b5a195b594b194a954965491548154) = box30300_2_gram66_run0 :=
  box30300_2_gram66_run0_eq

private def box30300_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram66_run0 0 0 5 6 (113849938213015) false).map Grid.toRows)
private def box30300_2_gram66_left : Option (Grid 12) := box30300_2_gram66_leftRows.map Grid.ofRows
private theorem box30300_2_gram66_left_eq : splitChild? row30300Orientation.signs box30300_2_gram66_run0 0 0 5 6 (113849938213015) false = box30300_2_gram66_left := by decide +kernel

private def box30300_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram66_run0 0 0 5 6 (113849938213015) true).map Grid.toRows)
private def box30300_2_gram66_right : Option (Grid 12) := box30300_2_gram66_rightRows.map Grid.ofRows
private theorem box30300_2_gram66_right_eq : splitChild? row30300Orientation.signs box30300_2_gram66_run0 0 0 5 6 (113849938213015) true = box30300_2_gram66_right := by decide +kernel

private def box30300_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram66_left.bind (run row30300Orientation.signs 12 0x93b7b3a797b5b361a361316063a861848154a265b1658564))).map Grid.toRows)
private def box30300_2_gram67_run0 : Option (Grid 12) := box30300_2_gram67_run0Rows.map Grid.ofRows
private theorem box30300_2_gram67_run0_eq : (box30300_2_gram66_left.bind (run row30300Orientation.signs 12 0x93b7b3a797b5b361a361316063a861848154a265b1658564)) = box30300_2_gram67_run0 := by decide +kernel

private theorem box30300_2_gram67_run : box30300_2_gram66_left.bind (run row30300Orientation.signs 12 0x93b7b3a797b5b361a361316063a861848154a265b1658564) = box30300_2_gram67_run0 :=
  box30300_2_gram67_run0_eq

private def box30300_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram67_run0 0 0 4 5 (92592735928902) false).map Grid.toRows)
private def box30300_2_gram67_left : Option (Grid 12) := box30300_2_gram67_leftRows.map Grid.ofRows
private theorem box30300_2_gram67_left_eq : splitChild? row30300Orientation.signs box30300_2_gram67_run0 0 0 4 5 (92592735928902) false = box30300_2_gram67_left := by decide +kernel

private def box30300_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram67_run0 0 0 4 5 (92592735928902) true).map Grid.toRows)
private def box30300_2_gram67_right : Option (Grid 12) := box30300_2_gram67_rightRows.map Grid.ofRows
private theorem box30300_2_gram67_right_eq : splitChild? row30300Orientation.signs box30300_2_gram67_run0 0 0 4 5 (92592735928902) true = box30300_2_gram67_right := by decide +kernel

private def box30300_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram67_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a39553629761b361936131607130321063a893b7b3a73196709697b571a5216561546052a6b176a1a3619361906150619051316075ba96b853a893b797b571a5a195b594b194618498648564a954965491548154))).map Grid.toRows)
private def box30300_2_gram68_run0 : Option (Grid 12) := box30300_2_gram68_run0Rows.map Grid.ofRows
private theorem box30300_2_gram68_run0_eq : (box30300_2_gram67_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a39553629761b361936131607130321063a893b7b3a73196709697b571a5216561546052a6b176a1a3619361906150619051316075ba96b853a893b797b571a5a195b594b194618498648564a954965491548154)) = box30300_2_gram68_run0 := by decide +kernel

private def box30300_2_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram68_run0.bind (run row30300Orientation.signs 12 0x93b7b3a7a39553629761b361936131607130321063a893b7))).map Grid.toRows)
private def box30300_2_gram68_run32 : Option (Grid 12) := box30300_2_gram68_run32Rows.map Grid.ofRows
private theorem box30300_2_gram68_run32_eq : (box30300_2_gram68_run0.bind (run row30300Orientation.signs 12 0x93b7b3a7a39553629761b361936131607130321063a893b7)) = box30300_2_gram68_run32 := by decide +kernel

private theorem box30300_2_gram68_run : box30300_2_gram67_left.bind (run row30300Orientation.signs 44 0x93b7b3a7a39553629761b361936131607130321063a893b7b3a73196709697b571a5216561546052a6b176a1a3619361906150619051316075ba96b853a893b797b571a5a195b594b194618498648564a954965491548154) = box30300_2_gram68_run32 :=
  run_from_eq row30300Orientation.signs 32 12 0x93b7b3a7a39553629761b361936131607130321063a893b7b3a73196709697b571a5216561546052a6b176a1a3619361906150619051316075ba96b853a893b797b571a5a195b594b194618498648564a954965491548154 box30300_2_gram68_run0_eq (box30300_2_gram68_run32_eq)

def box30300_2_gram68 : Tree 12 := .close 44 0x93b7b3a7a39553629761b361936131607130321063a893b7b3a73196709697b571a5216561546052a6b176a1a3619361906150619051316075ba96b853a893b797b571a5a195b594b194618498648564a954965491548154
private theorem box30300_2_gram68_checked : box30300_2_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box30300_2_gram68_run (by decide +kernel)

private def box30300_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram67_right.bind (run row30300Orientation.signs 23 0x93b7b3a797b575a4b59474a3a3824382b3619361316032103196b465746582652165b19461848564965491548154))).map Grid.toRows)
private def box30300_2_gram69_run0 : Option (Grid 12) := box30300_2_gram69_run0Rows.map Grid.ofRows
private theorem box30300_2_gram69_run0_eq : (box30300_2_gram67_right.bind (run row30300Orientation.signs 23 0x93b7b3a797b575a4b59474a3a3824382b3619361316032103196b465746582652165b19461848564965491548154)) = box30300_2_gram69_run0 := by decide +kernel

private theorem box30300_2_gram69_run : box30300_2_gram67_right.bind (run row30300Orientation.signs 23 0x93b7b3a797b575a4b59474a3a3824382b3619361316032103196b465746582652165b19461848564965491548154) = box30300_2_gram69_run0 :=
  box30300_2_gram69_run0_eq

def box30300_2_gram69 : Tree 12 := .close 23 0x93b7b3a797b575a4b59474a3a3824382b3619361316032103196b465746582652165b19461848564965491548154
private theorem box30300_2_gram69_checked : box30300_2_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram69_run (by decide +kernel)

def box30300_2_gram67 : Tree 12 := .split 12 0x93b7b3a797b5b361a361316063a861848154a265b1658564 4 5 (92592735928902) box30300_2_gram68 box30300_2_gram69
private theorem box30300_2_gram67_checked : box30300_2_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram67_run box30300_2_gram67_left_eq box30300_2_gram67_right_eq box30300_2_gram68_checked box30300_2_gram69_checked

private def box30300_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram66_right.bind (run row30300Orientation.signs 24 0x63b7b385b5947693536293613120321063a853a832a893b785b6319697b561b5b465a26582652165b5648564a6549654))).map Grid.toRows)
private def box30300_2_gram70_run0 : Option (Grid 12) := box30300_2_gram70_run0Rows.map Grid.ofRows
private theorem box30300_2_gram70_run0_eq : (box30300_2_gram66_right.bind (run row30300Orientation.signs 24 0x63b7b385b5947693536293613120321063a853a832a893b785b6319697b561b5b465a26582652165b5648564a6549654)) = box30300_2_gram70_run0 := by decide +kernel

private theorem box30300_2_gram70_run : box30300_2_gram66_right.bind (run row30300Orientation.signs 24 0x63b7b385b5947693536293613120321063a853a832a893b785b6319697b561b5b465a26582652165b5648564a6549654) = box30300_2_gram70_run0 :=
  box30300_2_gram70_run0_eq

def box30300_2_gram70 : Tree 12 := .close 24 0x63b7b385b5947693536293613120321063a853a832a893b785b6319697b561b5b465a26582652165b5648564a6549654
private theorem box30300_2_gram70_checked : box30300_2_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram70_run (by decide +kernel)

def box30300_2_gram66 : Tree 12 := .split 22 0x93b7b3a7b361a361316075ba63a86052ba61a36150616184a6b1819697b5a195b594b194a954965491548154 5 6 (113849938213015) box30300_2_gram67 box30300_2_gram70
private theorem box30300_2_gram66_checked : box30300_2_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram66_run box30300_2_gram66_left_eq box30300_2_gram66_right_eq box30300_2_gram67_checked box30300_2_gram70_checked

private def box30300_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram65_right.bind (run row30300Orientation.signs 32 0x32103298319893b721b68296319697b581b5b385b285928575a4b594b1946184b8649864b3619361316093b797b581b561b5b385b865b46574658265b165b194b5648564536496549154))).map Grid.toRows)
private def box30300_2_gram71_run0 : Option (Grid 12) := box30300_2_gram71_run0Rows.map Grid.ofRows
private theorem box30300_2_gram71_run0_eq : (box30300_2_gram65_right.bind (run row30300Orientation.signs 32 0x32103298319893b721b68296319697b581b5b385b285928575a4b594b1946184b8649864b3619361316093b797b581b561b5b385b865b46574658265b165b194b5648564536496549154)) = box30300_2_gram71_run0 := by decide +kernel

private def box30300_2_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram71_run0.bind (run row30300Orientation.signs 5 0x32103298319893b721b6))).map Grid.toRows)
private def box30300_2_gram71_run32 : Option (Grid 12) := box30300_2_gram71_run32Rows.map Grid.ofRows
private theorem box30300_2_gram71_run32_eq : (box30300_2_gram71_run0.bind (run row30300Orientation.signs 5 0x32103298319893b721b6)) = box30300_2_gram71_run32 := by decide +kernel

private theorem box30300_2_gram71_run : box30300_2_gram65_right.bind (run row30300Orientation.signs 37 0x32103298319893b721b68296319697b581b5b385b285928575a4b594b1946184b8649864b3619361316093b797b581b561b5b385b865b46574658265b165b194b5648564536496549154) = box30300_2_gram71_run32 :=
  run_from_eq row30300Orientation.signs 32 5 0x32103298319893b721b68296319697b581b5b385b285928575a4b594b1946184b8649864b3619361316093b797b581b561b5b385b865b46574658265b165b194b5648564536496549154 box30300_2_gram71_run0_eq (box30300_2_gram71_run32_eq)

def box30300_2_gram71 : Tree 12 := .close 37 0x32103298319893b721b68296319697b581b5b385b285928575a4b594b1946184b8649864b3619361316093b797b581b561b5b385b865b46574658265b165b194b5648564536496549154
private theorem box30300_2_gram71_checked : box30300_2_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram71_run (by decide +kernel)

def box30300_2_gram65 : Tree 12 := .split 3 0xa942b361a265 4 5 (98503444083134) box30300_2_gram66 box30300_2_gram71
private theorem box30300_2_gram65_checked : box30300_2_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram65_run box30300_2_gram65_left_eq box30300_2_gram65_right_eq box30300_2_gram66_checked box30300_2_gram71_checked

private def box30300_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram64_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_2_gram72_run0 : Option (Grid 12) := box30300_2_gram72_run0Rows.map Grid.ofRows
private theorem box30300_2_gram72_run0_eq : (box30300_2_gram64_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_2_gram72_run0 := by decide +kernel

private theorem box30300_2_gram72_run : box30300_2_gram64_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_2_gram72_run0 :=
  box30300_2_gram72_run0_eq

def box30300_2_gram72 : Tree 12 := .close 1 0x6054
private theorem box30300_2_gram72_checked : box30300_2_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram72_run (by decide +kernel)

def box30300_2_gram64 : Tree 12 := .split 9 0x3160312093b8b1942154b4652194a6549154 5 6 (122646310535749) box30300_2_gram65 box30300_2_gram72
private theorem box30300_2_gram64_checked : box30300_2_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram64_run box30300_2_gram64_left_eq box30300_2_gram64_right_eq box30300_2_gram65_checked box30300_2_gram72_checked

def box30300_2_gram50 : Tree 12 := .split 0 0x0 4 5 (86682027774670) box30300_2_gram51 box30300_2_gram64
private theorem box30300_2_gram50_checked : box30300_2_gram50.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box30300_2_gram50_run box30300_2_gram50_left_eq box30300_2_gram50_right_eq box30300_2_gram51_checked box30300_2_gram64_checked

private def box30300_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram49_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_2_gram73_run0 : Option (Grid 12) := box30300_2_gram73_run0Rows.map Grid.ofRows
private theorem box30300_2_gram73_run0_eq : (box30300_2_gram49_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_2_gram73_run0 := by decide +kernel

private theorem box30300_2_gram73_run : box30300_2_gram49_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_2_gram73_run0 :=
  box30300_2_gram73_run0_eq

def box30300_2_gram73 : Tree 12 := .close 1 0xb465
private theorem box30300_2_gram73_checked : box30300_2_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box30300_2_gram73_run (by decide +kernel)

def box30300_2_gram49 : Tree 12 := .split 2 0x60526542 5 6 (140239055181218) box30300_2_gram50 box30300_2_gram73
private theorem box30300_2_gram49_checked : box30300_2_gram49.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram49_run box30300_2_gram49_left_eq box30300_2_gram49_right_eq box30300_2_gram50_checked box30300_2_gram73_checked

def box30300_2_gram45 : Tree 12 := .split 1 0x5061 4 5 (63039195157742) box30300_2_gram46 box30300_2_gram49
theorem box30300_2_gram45_checked : box30300_2_gram45.checkToFrom row30300Orientation.signs (fun _ => false) box30300_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_2_gram45_run box30300_2_gram45_left_eq box30300_2_gram45_right_eq box30300_2_gram46_checked box30300_2_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
