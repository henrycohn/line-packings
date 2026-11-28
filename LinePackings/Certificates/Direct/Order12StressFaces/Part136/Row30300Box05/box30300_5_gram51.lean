module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram1_right.bind (run row30300Orientation.signs 1 0x85b6))).map Grid.toRows)
private def box30300_5_gram51_run0 : Option (Grid 12) := box30300_5_gram51_run0Rows.map Grid.ofRows
private theorem box30300_5_gram51_run0_eq : (box30300_5_gram1_right.bind (run row30300Orientation.signs 1 0x85b6)) = box30300_5_gram51_run0 := by decide +kernel

private theorem box30300_5_gram51_run : box30300_5_gram1_right.bind (run row30300Orientation.signs 1 0x85b6) = box30300_5_gram51_run0 :=
  box30300_5_gram51_run0_eq

private def box30300_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram51_run0 0 0 4 5 (65738790323292) false).map Grid.toRows)
private def box30300_5_gram51_left : Option (Grid 12) := box30300_5_gram51_leftRows.map Grid.ofRows
private theorem box30300_5_gram51_left_eq : splitChild? row30300Orientation.signs box30300_5_gram51_run0 0 0 4 5 (65738790323292) false = box30300_5_gram51_left := by decide +kernel

private def box30300_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram51_run0 0 0 4 5 (65738790323292) true).map Grid.toRows)
private def box30300_5_gram51_right : Option (Grid 12) := box30300_5_gram51_rightRows.map Grid.ofRows
private theorem box30300_5_gram51_right_eq : splitChild? row30300Orientation.signs box30300_5_gram51_run0 0 0 4 5 (65738790323292) true = box30300_5_gram51_right := by decide +kernel

private def box30300_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram51_left.bind (run row30300Orientation.signs 19 0x9154549191545491915454919154549191545491915454919154549191545491a94121949154))).map Grid.toRows)
private def box30300_5_gram52_run0 : Option (Grid 12) := box30300_5_gram52_run0Rows.map Grid.ofRows
private theorem box30300_5_gram52_run0_eq : (box30300_5_gram51_left.bind (run row30300Orientation.signs 19 0x9154549191545491915454919154549191545491915454919154549191545491a94121949154)) = box30300_5_gram52_run0 := by decide +kernel

private theorem box30300_5_gram52_run : box30300_5_gram51_left.bind (run row30300Orientation.signs 19 0x9154549191545491915454919154549191545491915454919154549191545491a94121949154) = box30300_5_gram52_run0 :=
  box30300_5_gram52_run0_eq

private def box30300_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram52_run0 0 0 5 6 (133592356711615) false).map Grid.toRows)
private def box30300_5_gram52_left : Option (Grid 12) := box30300_5_gram52_leftRows.map Grid.ofRows
private theorem box30300_5_gram52_left_eq : splitChild? row30300Orientation.signs box30300_5_gram52_run0 0 0 5 6 (133592356711615) false = box30300_5_gram52_left := by decide +kernel

private def box30300_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram52_run0 0 0 5 6 (133592356711615) true).map Grid.toRows)
private def box30300_5_gram52_right : Option (Grid 12) := box30300_5_gram52_rightRows.map Grid.ofRows
private theorem box30300_5_gram52_right_eq : splitChild? row30300Orientation.signs box30300_5_gram52_run0 0 0 5 6 (133592356711615) true = box30300_5_gram52_right := by decide +kernel

private def box30300_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram52_left.bind (run row30300Orientation.signs 19 0xb361a3613160615421546052506193b8a195b594b1946184a2548154b49681968564a9549654))).map Grid.toRows)
private def box30300_5_gram53_run0 : Option (Grid 12) := box30300_5_gram53_run0Rows.map Grid.ofRows
private theorem box30300_5_gram53_run0_eq : (box30300_5_gram52_left.bind (run row30300Orientation.signs 19 0xb361a3613160615421546052506193b8a195b594b1946184a2548154b49681968564a9549654)) = box30300_5_gram53_run0 := by decide +kernel

private theorem box30300_5_gram53_run : box30300_5_gram52_left.bind (run row30300Orientation.signs 19 0xb361a3613160615421546052506193b8a195b594b1946184a2548154b49681968564a9549654) = box30300_5_gram53_run0 :=
  box30300_5_gram53_run0_eq

private def box30300_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram53_run0 0 0 5 6 (119604298388764) false).map Grid.toRows)
private def box30300_5_gram53_left : Option (Grid 12) := box30300_5_gram53_leftRows.map Grid.ofRows
private theorem box30300_5_gram53_left_eq : splitChild? row30300Orientation.signs box30300_5_gram53_run0 0 0 5 6 (119604298388764) false = box30300_5_gram53_left := by decide +kernel

private def box30300_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram53_run0 0 0 5 6 (119604298388764) true).map Grid.toRows)
private def box30300_5_gram53_right : Option (Grid 12) := box30300_5_gram53_rightRows.map Grid.ofRows
private theorem box30300_5_gram53_right_eq : splitChild? row30300Orientation.signs box30300_5_gram53_run0 0 0 5 6 (119604298388764) true = box30300_5_gram53_right := by decide +kernel

private def box30300_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram53_left.bind (run row30300Orientation.signs 12 0x321032a8a3b731a6ba85a685a2858265216585646154a652))).map Grid.toRows)
private def box30300_5_gram54_run0 : Option (Grid 12) := box30300_5_gram54_run0Rows.map Grid.ofRows
private theorem box30300_5_gram54_run0_eq : (box30300_5_gram53_left.bind (run row30300Orientation.signs 12 0x321032a8a3b731a6ba85a685a2858265216585646154a652)) = box30300_5_gram54_run0 := by decide +kernel

private theorem box30300_5_gram54_run : box30300_5_gram53_left.bind (run row30300Orientation.signs 12 0x321032a8a3b731a6ba85a685a2858265216585646154a652) = box30300_5_gram54_run0 :=
  box30300_5_gram54_run0_eq

def box30300_5_gram54 : Tree 12 := .close 12 0x321032a8a3b731a6ba85a685a2858265216585646154a652
private theorem box30300_5_gram54_checked : box30300_5_gram54.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram53_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram54_run (by decide +kernel)

private def box30300_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram53_right.bind (run row30300Orientation.signs 23 0x31b8319893b7b3a797b5b594b194ba61a3619361a6313160b4968196a68598648564ba54965461546052b5615061))).map Grid.toRows)
private def box30300_5_gram55_run0 : Option (Grid 12) := box30300_5_gram55_run0Rows.map Grid.ofRows
private theorem box30300_5_gram55_run0_eq : (box30300_5_gram53_right.bind (run row30300Orientation.signs 23 0x31b8319893b7b3a797b5b594b194ba61a3619361a6313160b4968196a68598648564ba54965461546052b5615061)) = box30300_5_gram55_run0 := by decide +kernel

private theorem box30300_5_gram55_run : box30300_5_gram53_right.bind (run row30300Orientation.signs 23 0x31b8319893b7b3a797b5b594b194ba61a3619361a6313160b4968196a68598648564ba54965461546052b5615061) = box30300_5_gram55_run0 :=
  box30300_5_gram55_run0_eq

def box30300_5_gram55 : Tree 12 := .close 23 0x31b8319893b7b3a797b5b594b194ba61a3619361a6313160b4968196a68598648564ba54965461546052b5615061
private theorem box30300_5_gram55_checked : box30300_5_gram55.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram55_run (by decide +kernel)

def box30300_5_gram53 : Tree 12 := .split 19 0xb361a3613160615421546052506193b8a195b594b1946184a2548154b49681968564a9549654 5 6 (119604298388764) box30300_5_gram54 box30300_5_gram55
private theorem box30300_5_gram53_checked : box30300_5_gram53.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram53_run box30300_5_gram53_left_eq box30300_5_gram53_right_eq box30300_5_gram54_checked box30300_5_gram55_checked

private def box30300_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram52_right.bind (run row30300Orientation.signs 2 0xb4655491))).map Grid.toRows)
private def box30300_5_gram56_run0 : Option (Grid 12) := box30300_5_gram56_run0Rows.map Grid.ofRows
private theorem box30300_5_gram56_run0_eq : (box30300_5_gram52_right.bind (run row30300Orientation.signs 2 0xb4655491)) = box30300_5_gram56_run0 := by decide +kernel

private theorem box30300_5_gram56_run : box30300_5_gram52_right.bind (run row30300Orientation.signs 2 0xb4655491) = box30300_5_gram56_run0 :=
  box30300_5_gram56_run0_eq

def box30300_5_gram56 : Tree 12 := .close 2 0xb4655491
private theorem box30300_5_gram56_checked : box30300_5_gram56.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram56_run (by decide +kernel)

def box30300_5_gram52 : Tree 12 := .split 19 0x9154549191545491915454919154549191545491915454919154549191545491a94121949154 5 6 (133592356711615) box30300_5_gram53 box30300_5_gram56
private theorem box30300_5_gram52_checked : box30300_5_gram52.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram52_run box30300_5_gram52_left_eq box30300_5_gram52_right_eq box30300_5_gram53_checked box30300_5_gram56_checked

private def box30300_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram51_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154))).map Grid.toRows)
private def box30300_5_gram57_run0 : Option (Grid 12) := box30300_5_gram57_run0Rows.map Grid.ofRows
private theorem box30300_5_gram57_run0_eq : (box30300_5_gram51_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154)) = box30300_5_gram57_run0 := by decide +kernel

private theorem box30300_5_gram57_run : box30300_5_gram51_right.bind (run row30300Orientation.signs 4 0xb194b465a6549154) = box30300_5_gram57_run0 :=
  box30300_5_gram57_run0_eq

private def box30300_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram57_run0 0 0 5 6 (137037529192772) false).map Grid.toRows)
private def box30300_5_gram57_left : Option (Grid 12) := box30300_5_gram57_leftRows.map Grid.ofRows
private theorem box30300_5_gram57_left_eq : splitChild? row30300Orientation.signs box30300_5_gram57_run0 0 0 5 6 (137037529192772) false = box30300_5_gram57_left := by decide +kernel

private def box30300_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram57_run0 0 0 5 6 (137037529192772) true).map Grid.toRows)
private def box30300_5_gram57_right : Option (Grid 12) := box30300_5_gram57_rightRows.map Grid.ofRows
private theorem box30300_5_gram57_right_eq : splitChild? row30300Orientation.signs box30300_5_gram57_run0 0 0 5 6 (137037529192772) true = box30300_5_gram57_right := by decide +kernel

private theorem box30300_5_gram58_run : box30300_5_gram57_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram57_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram57_left

private def box30300_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram57_left 0 0 4 5 (89116408366095) false).map Grid.toRows)
private def box30300_5_gram58_left : Option (Grid 12) := box30300_5_gram58_leftRows.map Grid.ofRows
private theorem box30300_5_gram58_left_eq : splitChild? row30300Orientation.signs box30300_5_gram57_left 0 0 4 5 (89116408366095) false = box30300_5_gram58_left := by decide +kernel

private def box30300_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram57_left 0 0 4 5 (89116408366095) true).map Grid.toRows)
private def box30300_5_gram58_right : Option (Grid 12) := box30300_5_gram58_rightRows.map Grid.ofRows
private theorem box30300_5_gram58_right_eq : splitChild? row30300Orientation.signs box30300_5_gram57_left 0 0 4 5 (89116408366095) true = box30300_5_gram58_right := by decide +kernel

private def box30300_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram58_left.bind (run row30300Orientation.signs 5 0x31202154a94121949154))).map Grid.toRows)
private def box30300_5_gram59_run0 : Option (Grid 12) := box30300_5_gram59_run0Rows.map Grid.ofRows
private theorem box30300_5_gram59_run0_eq : (box30300_5_gram58_left.bind (run row30300Orientation.signs 5 0x31202154a94121949154)) = box30300_5_gram59_run0 := by decide +kernel

private theorem box30300_5_gram59_run : box30300_5_gram58_left.bind (run row30300Orientation.signs 5 0x31202154a94121949154) = box30300_5_gram59_run0 :=
  box30300_5_gram59_run0_eq

private def box30300_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram59_run0 0 0 5 6 (121326884629342) false).map Grid.toRows)
private def box30300_5_gram59_left : Option (Grid 12) := box30300_5_gram59_leftRows.map Grid.ofRows
private theorem box30300_5_gram59_left_eq : splitChild? row30300Orientation.signs box30300_5_gram59_run0 0 0 5 6 (121326884629342) false = box30300_5_gram59_left := by decide +kernel

private def box30300_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram59_run0 0 0 5 6 (121326884629342) true).map Grid.toRows)
private def box30300_5_gram59_right : Option (Grid 12) := box30300_5_gram59_rightRows.map Grid.ofRows
private theorem box30300_5_gram59_right_eq : splitChild? row30300Orientation.signs box30300_5_gram59_run0 0 0 5 6 (121326884629342) true = box30300_5_gram59_right := by decide +kernel

private theorem box30300_5_gram60_run : box30300_5_gram59_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram59_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram59_left

private def box30300_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram59_left 0 0 4 5 (77427599344693) false).map Grid.toRows)
private def box30300_5_gram60_left : Option (Grid 12) := box30300_5_gram60_leftRows.map Grid.ofRows
private theorem box30300_5_gram60_left_eq : splitChild? row30300Orientation.signs box30300_5_gram59_left 0 0 4 5 (77427599344693) false = box30300_5_gram60_left := by decide +kernel

private def box30300_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram59_left 0 0 4 5 (77427599344693) true).map Grid.toRows)
private def box30300_5_gram60_right : Option (Grid 12) := box30300_5_gram60_rightRows.map Grid.ofRows
private theorem box30300_5_gram60_right_eq : splitChild? row30300Orientation.signs box30300_5_gram59_left 0 0 4 5 (77427599344693) true = box30300_5_gram60_right := by decide +kernel

private def box30300_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram60_left.bind (run row30300Orientation.signs 16 0xa3613160a65260525061a1956184a954a2548154a94181964265856496549154))).map Grid.toRows)
private def box30300_5_gram61_run0 : Option (Grid 12) := box30300_5_gram61_run0Rows.map Grid.ofRows
private theorem box30300_5_gram61_run0_eq : (box30300_5_gram60_left.bind (run row30300Orientation.signs 16 0xa3613160a65260525061a1956184a954a2548154a94181964265856496549154)) = box30300_5_gram61_run0 := by decide +kernel

private theorem box30300_5_gram61_run : box30300_5_gram60_left.bind (run row30300Orientation.signs 16 0xa3613160a65260525061a1956184a954a2548154a94181964265856496549154) = box30300_5_gram61_run0 :=
  box30300_5_gram61_run0_eq

private def box30300_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram61_run0 0 0 5 6 (113471562347627) false).map Grid.toRows)
private def box30300_5_gram61_left : Option (Grid 12) := box30300_5_gram61_leftRows.map Grid.ofRows
private theorem box30300_5_gram61_left_eq : splitChild? row30300Orientation.signs box30300_5_gram61_run0 0 0 5 6 (113471562347627) false = box30300_5_gram61_left := by decide +kernel

private def box30300_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram61_run0 0 0 5 6 (113471562347627) true).map Grid.toRows)
private def box30300_5_gram61_right : Option (Grid 12) := box30300_5_gram61_rightRows.map Grid.ofRows
private theorem box30300_5_gram61_right_eq : splitChild? row30300Orientation.signs box30300_5_gram61_run0 0 0 5 6 (113471562347627) true = box30300_5_gram61_right := by decide +kernel

private def box30300_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram61_left.bind (run row30300Orientation.signs 24 0xa3b7b396938663a59385a365938253626352ba6193615310321093b853a831a6a6858265b16521659864856496546154))).map Grid.toRows)
private def box30300_5_gram62_run0 : Option (Grid 12) := box30300_5_gram62_run0Rows.map Grid.ofRows
private theorem box30300_5_gram62_run0_eq : (box30300_5_gram61_left.bind (run row30300Orientation.signs 24 0xa3b7b396938663a59385a365938253626352ba6193615310321093b853a831a6a6858265b16521659864856496546154)) = box30300_5_gram62_run0 := by decide +kernel

private theorem box30300_5_gram62_run : box30300_5_gram61_left.bind (run row30300Orientation.signs 24 0xa3b7b396938663a59385a365938253626352ba6193615310321093b853a831a6a6858265b16521659864856496546154) = box30300_5_gram62_run0 :=
  box30300_5_gram62_run0_eq

def box30300_5_gram62 : Tree 12 := .close 24 0xa3b7b396938663a59385a365938253626352ba6193615310321093b853a831a6a6858265b16521659864856496546154
private theorem box30300_5_gram62_checked : box30300_5_gram62.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram62_run (by decide +kernel)

private def box30300_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram61_right.bind (run row30300Orientation.signs 32 0xa45343a25362a342a4324351a2313120321063a8436532653165a65353626352a6313120321063a8a36532653165536153a853982165a2546154a3619361316093b8a6854265619498648564a654965460525061))).map Grid.toRows)
private def box30300_5_gram63_run0 : Option (Grid 12) := box30300_5_gram63_run0Rows.map Grid.ofRows
private theorem box30300_5_gram63_run0_eq : (box30300_5_gram61_right.bind (run row30300Orientation.signs 32 0xa45343a25362a342a4324351a2313120321063a8436532653165a65353626352a6313120321063a8a36532653165536153a853982165a2546154a3619361316093b8a6854265619498648564a654965460525061)) = box30300_5_gram63_run0 := by decide +kernel

private def box30300_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram63_run0.bind (run row30300Orientation.signs 10 0xa45343a25362a342a4324351a2313120321063a8))).map Grid.toRows)
private def box30300_5_gram63_run32 : Option (Grid 12) := box30300_5_gram63_run32Rows.map Grid.ofRows
private theorem box30300_5_gram63_run32_eq : (box30300_5_gram63_run0.bind (run row30300Orientation.signs 10 0xa45343a25362a342a4324351a2313120321063a8)) = box30300_5_gram63_run32 := by decide +kernel

private theorem box30300_5_gram63_run : box30300_5_gram61_right.bind (run row30300Orientation.signs 42 0xa45343a25362a342a4324351a2313120321063a8436532653165a65353626352a6313120321063a8a36532653165536153a853982165a2546154a3619361316093b8a6854265619498648564a654965460525061) = box30300_5_gram63_run32 :=
  run_from_eq row30300Orientation.signs 32 10 0xa45343a25362a342a4324351a2313120321063a8436532653165a65353626352a6313120321063a8a36532653165536153a853982165a2546154a3619361316093b8a6854265619498648564a654965460525061 box30300_5_gram63_run0_eq (box30300_5_gram63_run32_eq)

def box30300_5_gram63 : Tree 12 := .close 42 0xa45343a25362a342a4324351a2313120321063a8436532653165a65353626352a6313120321063a8a36532653165536153a853982165a2546154a3619361316093b8a6854265619498648564a654965460525061
private theorem box30300_5_gram63_checked : box30300_5_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram63_run (by decide +kernel)

def box30300_5_gram61 : Tree 12 := .split 16 0xa3613160a65260525061a1956184a954a2548154a94181964265856496549154 5 6 (113471562347627) box30300_5_gram62 box30300_5_gram63
private theorem box30300_5_gram61_checked : box30300_5_gram61.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram61_run box30300_5_gram61_left_eq box30300_5_gram61_right_eq box30300_5_gram62_checked box30300_5_gram63_checked

private def box30300_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram60_right.bind (run row30300Orientation.signs 14 0xb36131606184605250618196a195b465b194a9549654a25491548154))).map Grid.toRows)
private def box30300_5_gram64_run0 : Option (Grid 12) := box30300_5_gram64_run0Rows.map Grid.ofRows
private theorem box30300_5_gram64_run0_eq : (box30300_5_gram60_right.bind (run row30300Orientation.signs 14 0xb36131606184605250618196a195b465b194a9549654a25491548154)) = box30300_5_gram64_run0 := by decide +kernel

private theorem box30300_5_gram64_run : box30300_5_gram60_right.bind (run row30300Orientation.signs 14 0xb36131606184605250618196a195b465b194a9549654a25491548154) = box30300_5_gram64_run0 :=
  box30300_5_gram64_run0_eq

private def box30300_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram64_run0 0 0 5 6 (113471562347627) false).map Grid.toRows)
private def box30300_5_gram64_left : Option (Grid 12) := box30300_5_gram64_leftRows.map Grid.ofRows
private theorem box30300_5_gram64_left_eq : splitChild? row30300Orientation.signs box30300_5_gram64_run0 0 0 5 6 (113471562347627) false = box30300_5_gram64_left := by decide +kernel

private def box30300_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram64_run0 0 0 5 6 (113471562347627) true).map Grid.toRows)
private def box30300_5_gram64_right : Option (Grid 12) := box30300_5_gram64_rightRows.map Grid.ofRows
private theorem box30300_5_gram64_right_eq : splitChild? row30300Orientation.signs box30300_5_gram64_run0 0 0 5 6 (113471562347627) true = box30300_5_gram64_right := by decide +kernel

private def box30300_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram64_left.bind (run row30300Orientation.signs 9 0xa36131606052a6b1506193b8618481548564))).map Grid.toRows)
private def box30300_5_gram65_run0 : Option (Grid 12) := box30300_5_gram65_run0Rows.map Grid.ofRows
private theorem box30300_5_gram65_run0_eq : (box30300_5_gram64_left.bind (run row30300Orientation.signs 9 0xa36131606052a6b1506193b8618481548564)) = box30300_5_gram65_run0 := by decide +kernel

private theorem box30300_5_gram65_run : box30300_5_gram64_left.bind (run row30300Orientation.signs 9 0xa36131606052a6b1506193b8618481548564) = box30300_5_gram65_run0 :=
  box30300_5_gram65_run0_eq

private def box30300_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram65_run0 0 0 4 5 (83272003855394) false).map Grid.toRows)
private def box30300_5_gram65_left : Option (Grid 12) := box30300_5_gram65_leftRows.map Grid.ofRows
private theorem box30300_5_gram65_left_eq : splitChild? row30300Orientation.signs box30300_5_gram65_run0 0 0 4 5 (83272003855394) false = box30300_5_gram65_left := by decide +kernel

private def box30300_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram65_run0 0 0 4 5 (83272003855394) true).map Grid.toRows)
private def box30300_5_gram65_right : Option (Grid 12) := box30300_5_gram65_rightRows.map Grid.ofRows
private theorem box30300_5_gram65_right_eq : splitChild? row30300Orientation.signs box30300_5_gram65_run0 0 0 4 5 (83272003855394) true = box30300_5_gram65_right := by decide +kernel

private def box30300_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram65_left.bind (run row30300Orientation.signs 14 0x8563536263525320321053a831a6a195a68521658564a95491546154))).map Grid.toRows)
private def box30300_5_gram66_run0 : Option (Grid 12) := box30300_5_gram66_run0Rows.map Grid.ofRows
private theorem box30300_5_gram66_run0_eq : (box30300_5_gram65_left.bind (run row30300Orientation.signs 14 0x8563536263525320321053a831a6a195a68521658564a95491546154)) = box30300_5_gram66_run0 := by decide +kernel

private theorem box30300_5_gram66_run : box30300_5_gram65_left.bind (run row30300Orientation.signs 14 0x8563536263525320321053a831a6a195a68521658564a95491546154) = box30300_5_gram66_run0 :=
  box30300_5_gram66_run0_eq

def box30300_5_gram66 : Tree 12 := .close 14 0x8563536263525320321053a831a6a195a68521658564a95491546154
private theorem box30300_5_gram66_checked : box30300_5_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram65_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram66_run (by decide +kernel)

private def box30300_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram65_right.bind (run row30300Orientation.signs 32 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b86498649654a254925481546052a6b176a1ba61a3619361906150619051502196b871a5a195b865b465826542652165b594b19498648564a954a654965491546154))).map Grid.toRows)
private def box30300_5_gram67_run0 : Option (Grid 12) := box30300_5_gram67_run0Rows.map Grid.ofRows
private theorem box30300_5_gram67_run0_eq : (box30300_5_gram65_right.bind (run row30300Orientation.signs 32 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b86498649654a254925481546052a6b176a1ba61a3619361906150619051502196b871a5a195b865b465826542652165b594b19498648564a954a654965491546154)) = box30300_5_gram67_run0 := by decide +kernel

private def box30300_5_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram67_run0.bind (run row30300Orientation.signs 32 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b864))).map Grid.toRows)
private def box30300_5_gram67_run32 : Option (Grid 12) := box30300_5_gram67_run32Rows.map Grid.ofRows
private theorem box30300_5_gram67_run32_eq : (box30300_5_gram67_run0.bind (run row30300Orientation.signs 32 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b864)) = box30300_5_gram67_run32 := by decide +kernel

private def box30300_5_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram67_run32.bind (run row30300Orientation.signs 10 0x43a5a495a3954395a97397635362973276b1a361))).map Grid.toRows)
private def box30300_5_gram67_run64 : Option (Grid 12) := box30300_5_gram67_run64Rows.map Grid.ofRows
private theorem box30300_5_gram67_run64_eq : (box30300_5_gram67_run32.bind (run row30300Orientation.signs 10 0x43a5a495a3954395a97397635362973276b1a361)) = box30300_5_gram67_run64 := by decide +kernel

private theorem box30300_5_gram67_run : box30300_5_gram65_right.bind (run row30300Orientation.signs 74 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b86498649654a254925481546052a6b176a1ba61a3619361906150619051502196b871a5a195b865b465826542652165b594b19498648564a954a654965491546154) = box30300_5_gram67_run64 :=
  run_from_eq row30300Orientation.signs 32 42 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b86498649654a254925481546052a6b176a1ba61a3619361906150619051502196b871a5a195b865b465826542652165b594b19498648564a954a654965491546154 box30300_5_gram67_run0_eq (run_from_eq row30300Orientation.signs 32 10 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b864 box30300_5_gram67_run32_eq (box30300_5_gram67_run64_eq))

def box30300_5_gram67 : Tree 12 := .close 74 0x43a5a495a3954395a97397635362973276b1a361936171303120321063a872a83298319893b7b3a7709671a5b38531656052a6b1a3615361906150619760316075ba87b963a853a85398709697b5b594b194b86498649654a254925481546052a6b176a1ba61a3619361906150619051502196b871a5a195b865b465826542652165b594b19498648564a954a654965491546154
private theorem box30300_5_gram67_checked : box30300_5_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram67_run (by decide +kernel)

def box30300_5_gram65 : Tree 12 := .split 9 0xa36131606052a6b1506193b8618481548564 4 5 (83272003855394) box30300_5_gram66 box30300_5_gram67
private theorem box30300_5_gram65_checked : box30300_5_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram65_run box30300_5_gram65_left_eq box30300_5_gram65_right_eq box30300_5_gram66_checked box30300_5_gram67_checked

private def box30300_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram64_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8539842b6b26582652165b594b1946184b864986481545042a361936190514051316085b693b642b6b286b465b2658265b1658564a654965450626052b5615061))).map Grid.toRows)
private def box30300_5_gram68_run0 : Option (Grid 12) := box30300_5_gram68_run0Rows.map Grid.ofRows
private theorem box30300_5_gram68_run0_eq : (box30300_5_gram64_right.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8539842b6b26582652165b594b1946184b864986481545042a361936190514051316085b693b642b6b286b465b2658265b1658564a654965450626052b5615061)) = box30300_5_gram68_run0 := by decide +kernel

private def box30300_5_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram68_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8))).map Grid.toRows)
private def box30300_5_gram68_run32 : Option (Grid 12) := box30300_5_gram68_run32Rows.map Grid.ofRows
private theorem box30300_5_gram68_run32_eq : (box30300_5_gram68_run0.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8)) = box30300_5_gram68_run32 := by decide +kernel

private def box30300_5_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram68_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760))).map Grid.toRows)
private def box30300_5_gram68_run64 : Option (Grid 12) := box30300_5_gram68_run64Rows.map Grid.ofRows
private theorem box30300_5_gram68_run64_eq : (box30300_5_gram68_run32.bind (run row30300Orientation.signs 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760)) = box30300_5_gram68_run64 := by decide +kernel

private theorem box30300_5_gram68_run : box30300_5_gram64_right.bind (run row30300Orientation.signs 96 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8539842b6b26582652165b594b1946184b864986481545042a361936190514051316085b693b642b6b286b465b2658265b1658564a654965450626052b5615061) = box30300_5_gram68_run64 :=
  run_from_eq row30300Orientation.signs 32 64 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8539842b6b26582652165b594b1946184b864986481545042a361936190514051316085b693b642b6b286b465b2658265b1658564a654965450626052b5615061 box30300_5_gram68_run0_eq (run_from_eq row30300Orientation.signs 32 32 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8 box30300_5_gram68_run32_eq (box30300_5_gram68_run64_eq))

def box30300_5_gram68 : Tree 12 := .close 96 0x93b7b3a7a395b3855362973293613290316072a893b7b3a73196b385a365326590635362605290613290976093b7b3a7b385a365906350635362605290619760321087b9319670965063605276a193b7b3a797b571a5b3855063a36153619061316075ba96b863a853a83165986492546052a6b1ba61a3615061536096b853a8539842b6b26582652165b594b1946184b864986481545042a361936190514051316085b693b642b6b286b465b2658265b1658564a654965450626052b5615061
private theorem box30300_5_gram68_checked : box30300_5_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram68_run (by decide +kernel)

def box30300_5_gram64 : Tree 12 := .split 14 0xb36131606184605250618196a195b465b194a9549654a25491548154 5 6 (113471562347627) box30300_5_gram65 box30300_5_gram68
private theorem box30300_5_gram64_checked : box30300_5_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram64_run box30300_5_gram64_left_eq box30300_5_gram64_right_eq box30300_5_gram65_checked box30300_5_gram68_checked

def box30300_5_gram60 : Tree 12 := .split 0 0x0 4 5 (77427599344693) box30300_5_gram61 box30300_5_gram64
private theorem box30300_5_gram60_checked : box30300_5_gram60.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram60_run box30300_5_gram60_left_eq box30300_5_gram60_right_eq box30300_5_gram61_checked box30300_5_gram64_checked

private def box30300_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram59_right.bind (run row30300Orientation.signs 32 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a2656184986443926052ba61b561a36193615061316096b893b8b2988196a6858265b1946184b8649864815496b885b68196b465b16598648564a654965460525061))).map Grid.toRows)
private def box30300_5_gram69_run0 : Option (Grid 12) := box30300_5_gram69_run0Rows.map Grid.ofRows
private theorem box30300_5_gram69_run0_eq : (box30300_5_gram59_right.bind (run row30300Orientation.signs 32 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a2656184986443926052ba61b561a36193615061316096b893b8b2988196a6858265b1946184b8649864815496b885b68196b465b16598648564a654965460525061)) = box30300_5_gram69_run0 := by decide +kernel

private def box30300_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram69_run0.bind (run row30300Orientation.signs 31 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a265))).map Grid.toRows)
private def box30300_5_gram69_run32 : Option (Grid 12) := box30300_5_gram69_run32Rows.map Grid.ofRows
private theorem box30300_5_gram69_run32_eq : (box30300_5_gram69_run0.bind (run row30300Orientation.signs 31 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a265)) = box30300_5_gram69_run32 := by decide +kernel

private theorem box30300_5_gram69_run : box30300_5_gram59_right.bind (run row30300Orientation.signs 63 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a2656184986443926052ba61b561a36193615061316096b893b8b2988196a6858265b1946184b8649864815496b885b68196b465b16598648564a654965460525061) = box30300_5_gram69_run32 :=
  run_from_eq row30300Orientation.signs 32 31 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a2656184986443926052ba61b561a36193615061316096b893b8b2988196a6858265b1946184b8649864815496b885b68196b465b16598648564a654965460525061 box30300_5_gram69_run0_eq (box30300_5_gram69_run32_eq)

private def box30300_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram69_run32 0 0 4 5 (77427599344693) false).map Grid.toRows)
private def box30300_5_gram69_left : Option (Grid 12) := box30300_5_gram69_leftRows.map Grid.ofRows
private theorem box30300_5_gram69_left_eq : splitChild? row30300Orientation.signs box30300_5_gram69_run32 0 0 4 5 (77427599344693) false = box30300_5_gram69_left := by decide +kernel

private def box30300_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram69_run32 0 0 4 5 (77427599344693) true).map Grid.toRows)
private def box30300_5_gram69_right : Option (Grid 12) := box30300_5_gram69_rightRows.map Grid.ofRows
private theorem box30300_5_gram69_right_eq : splitChild? row30300Orientation.signs box30300_5_gram69_run32 0 0 4 5 (77427599344693) true = box30300_5_gram69_right := by decide +kernel

private def box30300_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram69_left.bind (run row30300Orientation.signs 32 0x63b7b35476939361435153419760316043b963a893b7b3a7709697b531b561847083605276a1b561b361a36193619061a631316063a853a8b3a78196809671a5a195a685a36561848564a95496549154815450635341))).map Grid.toRows)
private def box30300_5_gram70_run0 : Option (Grid 12) := box30300_5_gram70_run0Rows.map Grid.ofRows
private theorem box30300_5_gram70_run0_eq : (box30300_5_gram69_left.bind (run row30300Orientation.signs 32 0x63b7b35476939361435153419760316043b963a893b7b3a7709697b531b561847083605276a1b561b361a36193619061a631316063a853a8b3a78196809671a5a195a685a36561848564a95496549154815450635341)) = box30300_5_gram70_run0 := by decide +kernel

private def box30300_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram70_run0.bind (run row30300Orientation.signs 11 0x63b7b35476939361435153419760316043b963a893b7))).map Grid.toRows)
private def box30300_5_gram70_run32 : Option (Grid 12) := box30300_5_gram70_run32Rows.map Grid.ofRows
private theorem box30300_5_gram70_run32_eq : (box30300_5_gram70_run0.bind (run row30300Orientation.signs 11 0x63b7b35476939361435153419760316043b963a893b7)) = box30300_5_gram70_run32 := by decide +kernel

private theorem box30300_5_gram70_run : box30300_5_gram69_left.bind (run row30300Orientation.signs 43 0x63b7b35476939361435153419760316043b963a893b7b3a7709697b531b561847083605276a1b561b361a36193619061a631316063a853a8b3a78196809671a5a195a685a36561848564a95496549154815450635341) = box30300_5_gram70_run32 :=
  run_from_eq row30300Orientation.signs 32 11 0x63b7b35476939361435153419760316043b963a893b7b3a7709697b531b561847083605276a1b561b361a36193619061a631316063a853a8b3a78196809671a5a195a685a36561848564a95496549154815450635341 box30300_5_gram70_run0_eq (box30300_5_gram70_run32_eq)

def box30300_5_gram70 : Tree 12 := .close 43 0x63b7b35476939361435153419760316043b963a893b7b3a7709697b531b561847083605276a1b561b361a36193619061a631316063a853a8b3a78196809671a5a195a685a36561848564a95496549154815450635341
private theorem box30300_5_gram70_checked : box30300_5_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram70_run (by decide +kernel)

private def box30300_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram69_right.bind (run row30300Orientation.signs 8 0xb3a7ba85b385a365b564856453413160))).map Grid.toRows)
private def box30300_5_gram71_run0 : Option (Grid 12) := box30300_5_gram71_run0Rows.map Grid.ofRows
private theorem box30300_5_gram71_run0_eq : (box30300_5_gram69_right.bind (run row30300Orientation.signs 8 0xb3a7ba85b385a365b564856453413160)) = box30300_5_gram71_run0 := by decide +kernel

private theorem box30300_5_gram71_run : box30300_5_gram69_right.bind (run row30300Orientation.signs 8 0xb3a7ba85b385a365b564856453413160) = box30300_5_gram71_run0 :=
  box30300_5_gram71_run0_eq

def box30300_5_gram71 : Tree 12 := .close 8 0xb3a7ba85b385a365b564856453413160
private theorem box30300_5_gram71_checked : box30300_5_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram71_run (by decide +kernel)

def box30300_5_gram69 : Tree 12 := .split 63 0x43b993b76052b36193603160b3a750636052a94250636052906150636052a361534197b5618490635063316075ba96b863a853a8539842b68196b265a2656184986443926052ba61b561a36193615061316096b893b8b2988196a6858265b1946184b8649864815496b885b68196b465b16598648564a654965460525061 4 5 (77427599344693) box30300_5_gram70 box30300_5_gram71
private theorem box30300_5_gram69_checked : box30300_5_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram69_run box30300_5_gram69_left_eq box30300_5_gram69_right_eq box30300_5_gram70_checked box30300_5_gram71_checked

def box30300_5_gram59 : Tree 12 := .split 5 0x31202154a94121949154 5 6 (121326884629342) box30300_5_gram60 box30300_5_gram69
private theorem box30300_5_gram59_checked : box30300_5_gram59.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram59_run box30300_5_gram59_left_eq box30300_5_gram59_right_eq box30300_5_gram60_checked box30300_5_gram69_checked

private def box30300_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram58_right.bind (run row30300Orientation.signs 17 0x6052ba61506175bab594b1946184b864ba618196b465b1942194a654965491548154))).map Grid.toRows)
private def box30300_5_gram72_run0 : Option (Grid 12) := box30300_5_gram72_run0Rows.map Grid.ofRows
private theorem box30300_5_gram72_run0_eq : (box30300_5_gram58_right.bind (run row30300Orientation.signs 17 0x6052ba61506175bab594b1946184b864ba618196b465b1942194a654965491548154)) = box30300_5_gram72_run0 := by decide +kernel

private theorem box30300_5_gram72_run : box30300_5_gram58_right.bind (run row30300Orientation.signs 17 0x6052ba61506175bab594b1946184b864ba618196b465b1942194a654965491548154) = box30300_5_gram72_run0 :=
  box30300_5_gram72_run0_eq

private def box30300_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram72_run0 0 0 5 6 (121326884629342) false).map Grid.toRows)
private def box30300_5_gram72_left : Option (Grid 12) := box30300_5_gram72_leftRows.map Grid.ofRows
private theorem box30300_5_gram72_left_eq : splitChild? row30300Orientation.signs box30300_5_gram72_run0 0 0 5 6 (121326884629342) false = box30300_5_gram72_left := by decide +kernel

private def box30300_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram72_run0 0 0 5 6 (121326884629342) true).map Grid.toRows)
private def box30300_5_gram72_right : Option (Grid 12) := box30300_5_gram72_rightRows.map Grid.ofRows
private theorem box30300_5_gram72_right_eq : splitChild? row30300Orientation.signs box30300_5_gram72_run0 0 0 5 6 (121326884629342) true = box30300_5_gram72_right := by decide +kernel

private def box30300_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram72_left.bind (run row30300Orientation.signs 13 0x746575a4746575a4746575a4a94293b87465a265a6b1b1658564))).map Grid.toRows)
private def box30300_5_gram73_run0 : Option (Grid 12) := box30300_5_gram73_run0Rows.map Grid.ofRows
private theorem box30300_5_gram73_run0_eq : (box30300_5_gram72_left.bind (run row30300Orientation.signs 13 0x746575a4746575a4746575a4a94293b87465a265a6b1b1658564)) = box30300_5_gram73_run0 := by decide +kernel

private theorem box30300_5_gram73_run : box30300_5_gram72_left.bind (run row30300Orientation.signs 13 0x746575a4746575a4746575a4a94293b87465a265a6b1b1658564) = box30300_5_gram73_run0 :=
  box30300_5_gram73_run0_eq

private def box30300_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram73_run0 0 0 4 5 (100805217387496) false).map Grid.toRows)
private def box30300_5_gram73_left : Option (Grid 12) := box30300_5_gram73_leftRows.map Grid.ofRows
private theorem box30300_5_gram73_left_eq : splitChild? row30300Orientation.signs box30300_5_gram73_run0 0 0 4 5 (100805217387496) false = box30300_5_gram73_left := by decide +kernel

private def box30300_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram73_run0 0 0 4 5 (100805217387496) true).map Grid.toRows)
private def box30300_5_gram73_right : Option (Grid 12) := box30300_5_gram73_rightRows.map Grid.ofRows
private theorem box30300_5_gram73_right_eq : splitChild? row30300Orientation.signs box30300_5_gram73_run0 0 0 4 5 (100805217387496) true = box30300_5_gram73_right := by decide +kernel

private def box30300_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram73_left.bind (run row30300Orientation.signs 32 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7b37697b571a57465216575a46184986481546052a6b176a1ba61b361a3615061316075ba96b871a5a195746575a4b594b194618498648564a954965491548154))).map Grid.toRows)
private def box30300_5_gram74_run0 : Option (Grid 12) := box30300_5_gram74_run0Rows.map Grid.ofRows
private theorem box30300_5_gram74_run0_eq : (box30300_5_gram73_left.bind (run row30300Orientation.signs 32 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7b37697b571a57465216575a46184986481546052a6b176a1ba61b361a3615061316075ba96b871a5a195746575a4b594b194618498648564a954965491548154)) = box30300_5_gram74_run0 := by decide +kernel

private def box30300_5_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram74_run0.bind (run row30300Orientation.signs 32 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7))).map Grid.toRows)
private def box30300_5_gram74_run32 : Option (Grid 12) := box30300_5_gram74_run32Rows.map Grid.ofRows
private theorem box30300_5_gram74_run32_eq : (box30300_5_gram74_run0.bind (run row30300Orientation.signs 32 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7)) = box30300_5_gram74_run32 := by decide +kernel

private def box30300_5_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram74_run32.bind (run row30300Orientation.signs 12 0x539797a593a575835362321087b9539893b753b7b3a73196))).map Grid.toRows)
private def box30300_5_gram74_run64 : Option (Grid 12) := box30300_5_gram74_run64Rows.map Grid.ofRows
private theorem box30300_5_gram74_run64_eq : (box30300_5_gram74_run32.bind (run row30300Orientation.signs 12 0x539797a593a575835362321087b9539893b753b7b3a73196)) = box30300_5_gram74_run64 := by decide +kernel

private theorem box30300_5_gram74_run : box30300_5_gram73_left.bind (run row30300Orientation.signs 76 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7b37697b571a57465216575a46184986481546052a6b176a1ba61b361a3615061316075ba96b871a5a195746575a4b594b194618498648564a954965491548154) = box30300_5_gram74_run64 :=
  run_from_eq row30300Orientation.signs 32 44 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7b37697b571a57465216575a46184986481546052a6b176a1ba61b361a3615061316075ba96b871a5a195746575a4b594b194618498648564a954965491548154 box30300_5_gram74_run0_eq (run_from_eq row30300Orientation.signs 32 12 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7 box30300_5_gram74_run32_eq (box30300_5_gram74_run64_eq))

def box30300_5_gram74 : Tree 12 := .close 76 0x539797a593a575835362321087b9539893b753b7b3a7319698649761b361a3613160713096b863a893b7b3a73196709697b571a575a49864906370636052a6b176a1b361a3619361906150619051316075ba96b863a893b7b37697b571a57465216575a46184986481546052a6b176a1ba61b361a3615061316075ba96b871a5a195746575a4b594b194618498648564a954965491548154
private theorem box30300_5_gram74_checked : box30300_5_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram74_run (by decide +kernel)

private def box30300_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram73_right.bind (run row30300Orientation.signs 1 0x8654))).map Grid.toRows)
private def box30300_5_gram75_run0 : Option (Grid 12) := box30300_5_gram75_run0Rows.map Grid.ofRows
private theorem box30300_5_gram75_run0_eq : (box30300_5_gram73_right.bind (run row30300Orientation.signs 1 0x8654)) = box30300_5_gram75_run0 := by decide +kernel

private theorem box30300_5_gram75_run : box30300_5_gram73_right.bind (run row30300Orientation.signs 1 0x8654) = box30300_5_gram75_run0 :=
  box30300_5_gram75_run0_eq

def box30300_5_gram75 : Tree 12 := .close 1 0x8654
private theorem box30300_5_gram75_checked : box30300_5_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram75_run (by decide +kernel)

def box30300_5_gram73 : Tree 12 := .split 13 0x746575a4746575a4746575a4a94293b87465a265a6b1b1658564 4 5 (100805217387496) box30300_5_gram74 box30300_5_gram75
private theorem box30300_5_gram73_checked : box30300_5_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram73_run box30300_5_gram73_left_eq box30300_5_gram73_right_eq box30300_5_gram74_checked box30300_5_gram75_checked

private def box30300_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram72_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_5_gram76_run0 : Option (Grid 12) := box30300_5_gram76_run0Rows.map Grid.ofRows
private theorem box30300_5_gram76_run0_eq : (box30300_5_gram72_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_5_gram76_run0 := by decide +kernel

private theorem box30300_5_gram76_run : box30300_5_gram72_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_5_gram76_run0 :=
  box30300_5_gram76_run0_eq

def box30300_5_gram76 : Tree 12 := .close 1 0x6054
private theorem box30300_5_gram76_checked : box30300_5_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram76_run (by decide +kernel)

def box30300_5_gram72 : Tree 12 := .split 17 0x6052ba61506175bab594b1946184b864ba618196b465b1942194a654965491548154 5 6 (121326884629342) box30300_5_gram73 box30300_5_gram76
private theorem box30300_5_gram72_checked : box30300_5_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram72_run box30300_5_gram72_left_eq box30300_5_gram72_right_eq box30300_5_gram73_checked box30300_5_gram76_checked

def box30300_5_gram58 : Tree 12 := .split 0 0x0 4 5 (89116408366095) box30300_5_gram59 box30300_5_gram72
private theorem box30300_5_gram58_checked : box30300_5_gram58.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram57_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram58_run box30300_5_gram58_left_eq box30300_5_gram58_right_eq box30300_5_gram59_checked box30300_5_gram72_checked

private def box30300_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram57_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_5_gram77_run0 : Option (Grid 12) := box30300_5_gram77_run0Rows.map Grid.ofRows
private theorem box30300_5_gram77_run0_eq : (box30300_5_gram57_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_5_gram77_run0 := by decide +kernel

private theorem box30300_5_gram77_run : box30300_5_gram57_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_5_gram77_run0 :=
  box30300_5_gram77_run0_eq

def box30300_5_gram77 : Tree 12 := .close 1 0xb465
private theorem box30300_5_gram77_checked : box30300_5_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram77_run (by decide +kernel)

def box30300_5_gram57 : Tree 12 := .split 4 0xb194b465a6549154 5 6 (137037529192772) box30300_5_gram58 box30300_5_gram77
private theorem box30300_5_gram57_checked : box30300_5_gram57.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram57_run box30300_5_gram57_left_eq box30300_5_gram57_right_eq box30300_5_gram58_checked box30300_5_gram77_checked

def box30300_5_gram51 : Tree 12 := .split 1 0x85b6 4 5 (65738790323292) box30300_5_gram52 box30300_5_gram57
theorem box30300_5_gram51_checked : box30300_5_gram51.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_5_gram51_run box30300_5_gram51_left_eq box30300_5_gram51_right_eq box30300_5_gram52_checked box30300_5_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
