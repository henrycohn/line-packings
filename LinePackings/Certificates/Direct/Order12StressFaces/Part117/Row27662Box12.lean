module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27662_12_start : Option (Grid 12) := box27662_12_startRows.map Grid.ofRows
private theorem box27662_12_start_eq : (some (angleStart row27662Pattern row27662Cuts (208221114021707, 208590549928640))) = box27662_12_start := by decide +kernel

private def box27662_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_start.bind (run row27662Orientation.signs 13 0xa4815021215071303210b572a152a05270525021439021509240))).map Grid.toRows)
private def box27662_12_gram0_run0 : Option (Grid 12) := box27662_12_gram0_run0Rows.map Grid.ofRows
private theorem box27662_12_gram0_run0_eq : (box27662_12_start.bind (run row27662Orientation.signs 13 0xa4815021215071303210b572a152a05270525021439021509240)) = box27662_12_gram0_run0 := by decide +kernel

private theorem box27662_12_gram0_run : box27662_12_start.bind (run row27662Orientation.signs 13 0xa4815021215071303210b572a152a05270525021439021509240) = box27662_12_gram0_run0 :=
  box27662_12_gram0_run0_eq

private def box27662_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram0_run0 0 0 3 7 (119042240937054) false).map Grid.toRows)
private def box27662_12_gram0_left : Option (Grid 12) := box27662_12_gram0_leftRows.map Grid.ofRows
private theorem box27662_12_gram0_left_eq : splitChild? row27662Orientation.signs box27662_12_gram0_run0 0 0 3 7 (119042240937054) false = box27662_12_gram0_left := by decide +kernel

private def box27662_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram0_run0 0 0 3 7 (119042240937054) true).map Grid.toRows)
private def box27662_12_gram0_right : Option (Grid 12) := box27662_12_gram0_rightRows.map Grid.ofRows
private theorem box27662_12_gram0_right_eq : splitChild? row27662Orientation.signs box27662_12_gram0_run0 0 0 3 7 (119042240937054) true = box27662_12_gram0_right := by decide +kernel

private def box27662_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram0_left.bind (run row27662Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27662_12_gram1_run0 : Option (Grid 12) := box27662_12_gram1_run0Rows.map Grid.ofRows
private theorem box27662_12_gram1_run0_eq : (box27662_12_gram0_left.bind (run row27662Orientation.signs 1 0xb387)) = box27662_12_gram1_run0 := by decide +kernel

private theorem box27662_12_gram1_run : box27662_12_gram0_left.bind (run row27662Orientation.signs 1 0xb387) = box27662_12_gram1_run0 :=
  box27662_12_gram1_run0_eq

private def box27662_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram1_run0 0 0 1 7 (-114627030552552) false).map Grid.toRows)
private def box27662_12_gram1_left : Option (Grid 12) := box27662_12_gram1_leftRows.map Grid.ofRows
private theorem box27662_12_gram1_left_eq : splitChild? row27662Orientation.signs box27662_12_gram1_run0 0 0 1 7 (-114627030552552) false = box27662_12_gram1_left := by decide +kernel

private def box27662_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram1_run0 0 0 1 7 (-114627030552552) true).map Grid.toRows)
private def box27662_12_gram1_right : Option (Grid 12) := box27662_12_gram1_rightRows.map Grid.ofRows
private theorem box27662_12_gram1_right_eq : splitChild? row27662Orientation.signs box27662_12_gram1_run0 0 0 1 7 (-114627030552552) true = box27662_12_gram1_right := by decide +kernel

private def box27662_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram1_left.bind (run row27662Orientation.signs 7 0xba82a231321021a5a175a7818271))).map Grid.toRows)
private def box27662_12_gram2_run0 : Option (Grid 12) := box27662_12_gram2_run0Rows.map Grid.ofRows
private theorem box27662_12_gram2_run0_eq : (box27662_12_gram1_left.bind (run row27662Orientation.signs 7 0xba82a231321021a5a175a7818271)) = box27662_12_gram2_run0 := by decide +kernel

private theorem box27662_12_gram2_run : box27662_12_gram1_left.bind (run row27662Orientation.signs 7 0xba82a231321021a5a175a7818271) = box27662_12_gram2_run0 :=
  box27662_12_gram2_run0_eq

def box27662_12_gram2 : Tree 12 := .close 7 0xba82a231321021a5a175a7818271
private theorem box27662_12_gram2_checked : box27662_12_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_12_gram2_run (by decide +kernel)

private def box27662_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram1_right.bind (run row27662Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27662_12_gram3_run0 : Option (Grid 12) := box27662_12_gram3_run0Rows.map Grid.ofRows
private theorem box27662_12_gram3_run0_eq : (box27662_12_gram1_right.bind (run row27662Orientation.signs 1 0x5471)) = box27662_12_gram3_run0 := by decide +kernel

private theorem box27662_12_gram3_run : box27662_12_gram1_right.bind (run row27662Orientation.signs 1 0x5471) = box27662_12_gram3_run0 :=
  box27662_12_gram3_run0_eq

private def box27662_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram3_run0 0 0 3 7 (74847429221411) false).map Grid.toRows)
private def box27662_12_gram3_left : Option (Grid 12) := box27662_12_gram3_leftRows.map Grid.ofRows
private theorem box27662_12_gram3_left_eq : splitChild? row27662Orientation.signs box27662_12_gram3_run0 0 0 3 7 (74847429221411) false = box27662_12_gram3_left := by decide +kernel

private def box27662_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram3_run0 0 0 3 7 (74847429221411) true).map Grid.toRows)
private def box27662_12_gram3_right : Option (Grid 12) := box27662_12_gram3_rightRows.map Grid.ofRows
private theorem box27662_12_gram3_right_eq : splitChild? row27662Orientation.signs box27662_12_gram3_run0 0 0 3 7 (74847429221411) true = box27662_12_gram3_right := by decide +kernel

private def box27662_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram3_left.bind (run row27662Orientation.signs 32 0xb0a4b094a084b493b0834083ba73b473a4738073a04380437043403143b9b7a8b4a8b3a8b497b387a38797b480a4b493a783ba73a04343b9b7a8b4a873a8b3a7a475a783ba73a753))).map Grid.toRows)
private def box27662_12_gram4_run0 : Option (Grid 12) := box27662_12_gram4_run0Rows.map Grid.ofRows
private theorem box27662_12_gram4_run0_eq : (box27662_12_gram3_left.bind (run row27662Orientation.signs 32 0xb0a4b094a084b493b0834083ba73b473a4738073a04380437043403143b9b7a8b4a8b3a8b497b387a38797b480a4b493a783ba73a04343b9b7a8b4a873a8b3a7a475a783ba73a753)) = box27662_12_gram4_run0 := by decide +kernel

private def box27662_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram4_run0.bind (run row27662Orientation.signs 4 0xb0a4b094a084b493))).map Grid.toRows)
private def box27662_12_gram4_run32 : Option (Grid 12) := box27662_12_gram4_run32Rows.map Grid.ofRows
private theorem box27662_12_gram4_run32_eq : (box27662_12_gram4_run0.bind (run row27662Orientation.signs 4 0xb0a4b094a084b493)) = box27662_12_gram4_run32 := by decide +kernel

private theorem box27662_12_gram4_run : box27662_12_gram3_left.bind (run row27662Orientation.signs 36 0xb0a4b094a084b493b0834083ba73b473a4738073a04380437043403143b9b7a8b4a8b3a8b497b387a38797b480a4b493a783ba73a04343b9b7a8b4a873a8b3a7a475a783ba73a753) = box27662_12_gram4_run32 :=
  run_from_eq row27662Orientation.signs 32 4 0xb0a4b094a084b493b0834083ba73b473a4738073a04380437043403143b9b7a8b4a8b3a8b497b387a38797b480a4b493a783ba73a04343b9b7a8b4a873a8b3a7a475a783ba73a753 box27662_12_gram4_run0_eq (box27662_12_gram4_run32_eq)

def box27662_12_gram4 : Tree 12 := .close 36 0xb0a4b094a084b493b0834083ba73b473a4738073a04380437043403143b9b7a8b4a8b3a8b497b387a38797b480a4b493a783ba73a04343b9b7a8b4a873a8b3a7a475a783ba73a753
private theorem box27662_12_gram4_checked : box27662_12_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27662_12_gram4_run (by decide +kernel)

private theorem box27662_12_gram5_run : box27662_12_gram3_right.bind (run row27662Orientation.signs 0 0x0) = box27662_12_gram3_right :=
  run_from_zero row27662Orientation.signs 0 box27662_12_gram3_right

private def box27662_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram3_right 0 0 1 7 (-70607596018505) false).map Grid.toRows)
private def box27662_12_gram5_left : Option (Grid 12) := box27662_12_gram5_leftRows.map Grid.ofRows
private theorem box27662_12_gram5_left_eq : splitChild? row27662Orientation.signs box27662_12_gram3_right 0 0 1 7 (-70607596018505) false = box27662_12_gram5_left := by decide +kernel

private def box27662_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram3_right 0 0 1 7 (-70607596018505) true).map Grid.toRows)
private def box27662_12_gram5_right : Option (Grid 12) := box27662_12_gram5_rightRows.map Grid.ofRows
private theorem box27662_12_gram5_right_eq : splitChild? row27662Orientation.signs box27662_12_gram3_right 0 0 1 7 (-70607596018505) true = box27662_12_gram5_right := by decide +kernel

private def box27662_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram5_left.bind (run row27662Orientation.signs 11 0x50213210213032102130321095412130917382713271))).map Grid.toRows)
private def box27662_12_gram6_run0 : Option (Grid 12) := box27662_12_gram6_run0Rows.map Grid.ofRows
private theorem box27662_12_gram6_run0_eq : (box27662_12_gram5_left.bind (run row27662Orientation.signs 11 0x50213210213032102130321095412130917382713271)) = box27662_12_gram6_run0 := by decide +kernel

private theorem box27662_12_gram6_run : box27662_12_gram5_left.bind (run row27662Orientation.signs 11 0x50213210213032102130321095412130917382713271) = box27662_12_gram6_run0 :=
  box27662_12_gram6_run0_eq

private def box27662_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram6_run0 0 0 3 7 (96944835079232) false).map Grid.toRows)
private def box27662_12_gram6_left : Option (Grid 12) := box27662_12_gram6_leftRows.map Grid.ofRows
private theorem box27662_12_gram6_left_eq : splitChild? row27662Orientation.signs box27662_12_gram6_run0 0 0 3 7 (96944835079232) false = box27662_12_gram6_left := by decide +kernel

private def box27662_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram6_run0 0 0 3 7 (96944835079232) true).map Grid.toRows)
private def box27662_12_gram6_right : Option (Grid 12) := box27662_12_gram6_rightRows.map Grid.ofRows
private theorem box27662_12_gram6_right_eq : splitChild? row27662Orientation.signs box27662_12_gram6_run0 0 0 3 7 (96944835079232) true = box27662_12_gram6_right := by decide +kernel

private def box27662_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram6_left.bind (run row27662Orientation.signs 8 0xb193b387a783b0839873957380737031))).map Grid.toRows)
private def box27662_12_gram7_run0 : Option (Grid 12) := box27662_12_gram7_run0Rows.map Grid.ofRows
private theorem box27662_12_gram7_run0_eq : (box27662_12_gram6_left.bind (run row27662Orientation.signs 8 0xb193b387a783b0839873957380737031)) = box27662_12_gram7_run0 := by decide +kernel

private theorem box27662_12_gram7_run : box27662_12_gram6_left.bind (run row27662Orientation.signs 8 0xb193b387a783b0839873957380737031) = box27662_12_gram7_run0 :=
  box27662_12_gram7_run0_eq

private def box27662_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram7_run0 0 0 1 7 (-92617313285529) false).map Grid.toRows)
private def box27662_12_gram7_left : Option (Grid 12) := box27662_12_gram7_leftRows.map Grid.ofRows
private theorem box27662_12_gram7_left_eq : splitChild? row27662Orientation.signs box27662_12_gram7_run0 0 0 1 7 (-92617313285529) false = box27662_12_gram7_left := by decide +kernel

private def box27662_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram7_run0 0 0 1 7 (-92617313285529) true).map Grid.toRows)
private def box27662_12_gram7_right : Option (Grid 12) := box27662_12_gram7_rightRows.map Grid.ofRows
private theorem box27662_12_gram7_right_eq : splitChild? row27662Orientation.signs box27662_12_gram7_run0 0 0 1 7 (-92617313285529) true = box27662_12_gram7_right := by decide +kernel

private def box27662_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram7_left.bind (run row27662Orientation.signs 32 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a93021303210a9b8b1a8b1a7ba738273a7535043b2815271a0519741a0314031532150214350984021303210b187a17591732173a0738073504354714371827132717031))).map Grid.toRows)
private def box27662_12_gram8_run0 : Option (Grid 12) := box27662_12_gram8_run0Rows.map Grid.ofRows
private theorem box27662_12_gram8_run0_eq : (box27662_12_gram7_left.bind (run row27662Orientation.signs 32 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a93021303210a9b8b1a8b1a7ba738273a7535043b2815271a0519741a0314031532150214350984021303210b187a17591732173a0738073504354714371827132717031)) = box27662_12_gram8_run0 := by decide +kernel

private def box27662_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram8_run0.bind (run row27662Orientation.signs 32 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a9302130))).map Grid.toRows)
private def box27662_12_gram8_run32 : Option (Grid 12) := box27662_12_gram8_run32Rows.map Grid.ofRows
private theorem box27662_12_gram8_run32_eq : (box27662_12_gram8_run0.bind (run row27662Orientation.signs 32 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a9302130)) = box27662_12_gram8_run32 := by decide +kernel

private def box27662_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram8_run32.bind (run row27662Orientation.signs 18 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540))).map Grid.toRows)
private def box27662_12_gram8_run64 : Option (Grid 12) := box27662_12_gram8_run64Rows.map Grid.ofRows
private theorem box27662_12_gram8_run64_eq : (box27662_12_gram8_run32.bind (run row27662Orientation.signs 18 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540)) = box27662_12_gram8_run64 := by decide +kernel

private theorem box27662_12_gram8_run : box27662_12_gram7_left.bind (run row27662Orientation.signs 82 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a93021303210a9b8b1a8b1a7ba738273a7535043b2815271a0519741a0314031532150214350984021303210b187a17591732173a0738073504354714371827132717031) = box27662_12_gram8_run64 :=
  run_from_eq row27662Orientation.signs 32 50 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a93021303210a9b8b1a8b1a7ba738273a7535043b2815271a0519741a0314031532150214350984021303210b187a17591732173a0738073504354714371827132717031 box27662_12_gram8_run0_eq (run_from_eq row27662Orientation.signs 32 18 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a9302130 box27662_12_gram8_run32_eq (box27662_12_gram8_run64_eq))

def box27662_12_gram8 : Tree 12 := .close 82 0xb095b0a4b094a094905495a3ba93b593b4935043b071a0514031b321a321a49043509540534054302130321053b943a940a9a9b8b5a8b4a8b1a8b3a7a47598a395a3ba93b193a2838573a953a75381327032a971b2718521b321532150219540a93021303210a9b8b1a8b1a7ba738273a7535043b2815271a0519741a0314031532150214350984021303210b187a17591732173a0738073504354714371827132717031
private theorem box27662_12_gram8_checked : box27662_12_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27662_12_gram8_run (by decide +kernel)

private def box27662_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram7_right.bind (run row27662Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27662_12_gram9_run0 : Option (Grid 12) := box27662_12_gram9_run0Rows.map Grid.ofRows
private theorem box27662_12_gram9_run0_eq : (box27662_12_gram7_right.bind (run row27662Orientation.signs 2 0x85415471)) = box27662_12_gram9_run0 := by decide +kernel

private theorem box27662_12_gram9_run : box27662_12_gram7_right.bind (run row27662Orientation.signs 2 0x85415471) = box27662_12_gram9_run0 :=
  box27662_12_gram9_run0_eq

private def box27662_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram9_run0 0 0 3 7 (85896132150321) false).map Grid.toRows)
private def box27662_12_gram9_left : Option (Grid 12) := box27662_12_gram9_leftRows.map Grid.ofRows
private theorem box27662_12_gram9_left_eq : splitChild? row27662Orientation.signs box27662_12_gram9_run0 0 0 3 7 (85896132150321) false = box27662_12_gram9_left := by decide +kernel

private def box27662_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram9_run0 0 0 3 7 (85896132150321) true).map Grid.toRows)
private def box27662_12_gram9_right : Option (Grid 12) := box27662_12_gram9_rightRows.map Grid.ofRows
private theorem box27662_12_gram9_right_eq : splitChild? row27662Orientation.signs box27662_12_gram9_run0 0 0 3 7 (85896132150321) true = box27662_12_gram9_right := by decide +kernel

private def box27662_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram9_left.bind (run row27662Orientation.signs 12 0x50434371403143b9b4a8b3a7a4754375a783ba73a7535371))).map Grid.toRows)
private def box27662_12_gram10_run0 : Option (Grid 12) := box27662_12_gram10_run0Rows.map Grid.ofRows
private theorem box27662_12_gram10_run0_eq : (box27662_12_gram9_left.bind (run row27662Orientation.signs 12 0x50434371403143b9b4a8b3a7a4754375a783ba73a7535371)) = box27662_12_gram10_run0 := by decide +kernel

private theorem box27662_12_gram10_run : box27662_12_gram9_left.bind (run row27662Orientation.signs 12 0x50434371403143b9b4a8b3a7a4754375a783ba73a7535371) = box27662_12_gram10_run0 :=
  box27662_12_gram10_run0_eq

def box27662_12_gram10 : Tree 12 := .close 12 0x50434371403143b9b4a8b3a7a4754375a783ba73a7535371
private theorem box27662_12_gram10_checked : box27662_12_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27662_12_gram10_run (by decide +kernel)

private def box27662_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram9_right.bind (run row27662Orientation.signs 31 0xb0a4b094a084a043b49043b940b9b4a8b094a481b081a1b8b4a8b175b593b193ba73b5a8b3a7b497a475a783ba738573917381738073a753975353717031))).map Grid.toRows)
private def box27662_12_gram11_run0 : Option (Grid 12) := box27662_12_gram11_run0Rows.map Grid.ofRows
private theorem box27662_12_gram11_run0_eq : (box27662_12_gram9_right.bind (run row27662Orientation.signs 31 0xb0a4b094a084a043b49043b940b9b4a8b094a481b081a1b8b4a8b175b593b193ba73b5a8b3a7b497a475a783ba738573917381738073a753975353717031)) = box27662_12_gram11_run0 := by decide +kernel

private theorem box27662_12_gram11_run : box27662_12_gram9_right.bind (run row27662Orientation.signs 31 0xb0a4b094a084a043b49043b940b9b4a8b094a481b081a1b8b4a8b175b593b193ba73b5a8b3a7b497a475a783ba738573917381738073a753975353717031) = box27662_12_gram11_run0 :=
  box27662_12_gram11_run0_eq

def box27662_12_gram11 : Tree 12 := .close 31 0xb0a4b094a084a043b49043b940b9b4a8b094a481b081a1b8b4a8b175b593b193ba73b5a8b3a7b497a475a783ba738573917381738073a753975353717031
private theorem box27662_12_gram11_checked : box27662_12_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box27662_12_gram11_run (by decide +kernel)

def box27662_12_gram9 : Tree 12 := .split 2 0x85415471 3 7 (85896132150321) box27662_12_gram10 box27662_12_gram11
private theorem box27662_12_gram9_checked : box27662_12_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27662_12_gram9_run box27662_12_gram9_left_eq box27662_12_gram9_right_eq box27662_12_gram10_checked box27662_12_gram11_checked

def box27662_12_gram7 : Tree 12 := .split 8 0xb193b387a783b0839873957380737031 1 7 (-92617313285529) box27662_12_gram8 box27662_12_gram9
private theorem box27662_12_gram7_checked : box27662_12_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27662_12_gram7_run box27662_12_gram7_left_eq box27662_12_gram7_right_eq box27662_12_gram8_checked box27662_12_gram9_checked

private def box27662_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram6_right.bind (run row27662Orientation.signs 32 0xba73a7539753a982813280327032532150219840213032108273925321303210213032108521532121303210b19395412130b397a175b08398739573827391738073a75332717031))).map Grid.toRows)
private def box27662_12_gram12_run0 : Option (Grid 12) := box27662_12_gram12_run0Rows.map Grid.ofRows
private theorem box27662_12_gram12_run0_eq : (box27662_12_gram6_right.bind (run row27662Orientation.signs 32 0xba73a7539753a982813280327032532150219840213032108273925321303210213032108521532121303210b19395412130b397a175b08398739573827391738073a75332717031)) = box27662_12_gram12_run0 := by decide +kernel

private def box27662_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram12_run0.bind (run row27662Orientation.signs 4 0xba73a7539753a982))).map Grid.toRows)
private def box27662_12_gram12_run32 : Option (Grid 12) := box27662_12_gram12_run32Rows.map Grid.ofRows
private theorem box27662_12_gram12_run32_eq : (box27662_12_gram12_run0.bind (run row27662Orientation.signs 4 0xba73a7539753a982)) = box27662_12_gram12_run32 := by decide +kernel

private theorem box27662_12_gram12_run : box27662_12_gram6_right.bind (run row27662Orientation.signs 36 0xba73a7539753a982813280327032532150219840213032108273925321303210213032108521532121303210b19395412130b397a175b08398739573827391738073a75332717031) = box27662_12_gram12_run32 :=
  run_from_eq row27662Orientation.signs 32 4 0xba73a7539753a982813280327032532150219840213032108273925321303210213032108521532121303210b19395412130b397a175b08398739573827391738073a75332717031 box27662_12_gram12_run0_eq (box27662_12_gram12_run32_eq)

private def box27662_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram12_run32 0 0 1 7 (-88877925024045) false).map Grid.toRows)
private def box27662_12_gram12_left : Option (Grid 12) := box27662_12_gram12_leftRows.map Grid.ofRows
private theorem box27662_12_gram12_left_eq : splitChild? row27662Orientation.signs box27662_12_gram12_run32 0 0 1 7 (-88877925024045) false = box27662_12_gram12_left := by decide +kernel

private def box27662_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_12_gram12_run32 0 0 1 7 (-88877925024045) true).map Grid.toRows)
private def box27662_12_gram12_right : Option (Grid 12) := box27662_12_gram12_rightRows.map Grid.ofRows
private theorem box27662_12_gram12_right_eq : splitChild? row27662Orientation.signs box27662_12_gram12_run32 0 0 1 7 (-88877925024045) true = box27662_12_gram12_right := by decide +kernel

private def box27662_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram12_left.bind (run row27662Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27662_12_gram13_run0 : Option (Grid 12) := box27662_12_gram13_run0Rows.map Grid.ofRows
private theorem box27662_12_gram13_run0_eq : (box27662_12_gram12_left.bind (run row27662Orientation.signs 1 0x3271)) = box27662_12_gram13_run0 := by decide +kernel

private theorem box27662_12_gram13_run : box27662_12_gram12_left.bind (run row27662Orientation.signs 1 0x3271) = box27662_12_gram13_run0 :=
  box27662_12_gram13_run0_eq

def box27662_12_gram13 : Tree 12 := .close 1 0x3271
private theorem box27662_12_gram13_checked : box27662_12_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_12_gram13_run (by decide +kernel)

private def box27662_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram12_right.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175b194ba93b5939753435098409540a9b8b5a8b4a8b497a47598a3ba93a953a7535043403153214350a9b8a975b073807350436352a97185715471437152717031))).map Grid.toRows)
private def box27662_12_gram14_run0 : Option (Grid 12) := box27662_12_gram14_run0Rows.map Grid.ofRows
private theorem box27662_12_gram14_run0_eq : (box27662_12_gram12_right.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175b194ba93b5939753435098409540a9b8b5a8b4a8b497a47598a3ba93a953a7535043403153214350a9b8a975b073807350436352a97185715471437152717031)) = box27662_12_gram14_run0 := by decide +kernel

private def box27662_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram14_run0.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175))).map Grid.toRows)
private def box27662_12_gram14_run32 : Option (Grid 12) := box27662_12_gram14_run32Rows.map Grid.ofRows
private theorem box27662_12_gram14_run32_eq : (box27662_12_gram14_run0.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175)) = box27662_12_gram14_run32 := by decide +kernel

private def box27662_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram14_run32.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8))).map Grid.toRows)
private def box27662_12_gram14_run64 : Option (Grid 12) := box27662_12_gram14_run64Rows.map Grid.ofRows
private theorem box27662_12_gram14_run64_eq : (box27662_12_gram14_run32.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8)) = box27662_12_gram14_run64 := by decide +kernel

private def box27662_12_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram14_run64.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b321))).map Grid.toRows)
private def box27662_12_gram14_run96 : Option (Grid 12) := box27662_12_gram14_run96Rows.map Grid.ofRows
private theorem box27662_12_gram14_run96_eq : (box27662_12_gram14_run64.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b321)) = box27662_12_gram14_run96 := by decide +kernel

private def box27662_12_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram14_run96.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281))).map Grid.toRows)
private def box27662_12_gram14_run128 : Option (Grid 12) := box27662_12_gram14_run128Rows.map Grid.ofRows
private theorem box27662_12_gram14_run128_eq : (box27662_12_gram14_run96.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281)) = box27662_12_gram14_run128 := by decide +kernel

private def box27662_12_gram14_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram14_run128.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781))).map Grid.toRows)
private def box27662_12_gram14_run160 : Option (Grid 12) := box27662_12_gram14_run160Rows.map Grid.ofRows
private theorem box27662_12_gram14_run160_eq : (box27662_12_gram14_run128.bind (run row27662Orientation.signs 32 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781)) = box27662_12_gram14_run160 := by decide +kernel

private def box27662_12_gram14_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram14_run160.bind (run row27662Orientation.signs 18 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043))).map Grid.toRows)
private def box27662_12_gram14_run192 : Option (Grid 12) := box27662_12_gram14_run192Rows.map Grid.ofRows
private theorem box27662_12_gram14_run192_eq : (box27662_12_gram14_run160.bind (run row27662Orientation.signs 18 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043)) = box27662_12_gram14_run192 := by decide +kernel

private theorem box27662_12_gram14_run : box27662_12_gram12_right.bind (run row27662Orientation.signs 210 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175b194ba93b5939753435098409540a9b8b5a8b4a8b497a47598a3ba93a953a7535043403153214350a9b8a975b073807350436352a97185715471437152717031) = box27662_12_gram14_run192 :=
  run_from_eq row27662Orientation.signs 32 178 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175b194ba93b5939753435098409540a9b8b5a8b4a8b497a47598a3ba93a953a7535043403153214350a9b8a975b073807350436352a97185715471437152717031 box27662_12_gram14_run0_eq (run_from_eq row27662Orientation.signs 32 146 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175 box27662_12_gram14_run32_eq (run_from_eq row27662Orientation.signs 32 114 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8 box27662_12_gram14_run64_eq (run_from_eq row27662Orientation.signs 32 82 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b321 box27662_12_gram14_run96_eq (run_from_eq row27662Orientation.signs 32 50 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281 box27662_12_gram14_run128_eq (run_from_eq row27662Orientation.signs 32 18 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781 box27662_12_gram14_run160_eq (box27662_12_gram14_run192_eq))))))

def box27662_12_gram14 : Tree 12 := .close 210 0xb0a4b094ba844031b490435043b9b4a8b0a660b5ba75a475b094a08465a3b593a0435043b062a781a481b281a751a4514051b321b49043509540632043b9a3b8a1b8b4a895b7b0a6b27660b5a475b175a175b394b194b094a08465a3a0435043b062a781a481b281a75140317621b321b49043506320612043b9a1b8b7a8b4a861b7b27660b5a475b175a175b194b09465a3ba93b593a9539753504376b2a781a481b281b071a7514031b32143509540632043b9a1b8b7a8b4a8b497b27660b5a475b175a175b194b09465a3ba93b593504376b265a2a781a481b281b071a7514031b32143b9a1b8b7a8b4a8b497a2b6b276a475b175a175b194ba93b59376b2a781a481b281a751b321a1b8b7a8b4a8b497a475b175b194ba93b593a751b3216320a9b8b7a8b4a8b497b276a475b175a17595a3ba93b593a953975376b26052a781a481b281a751b32198409540a9b8a1b8b276b194504376b2b2814031b4a8b497b175b194ba93b5939753435098409540a9b8b5a8b4a8b497a47598a3ba93a953a7535043403153214350a9b8a975b073807350436352a97185715471437152717031
private theorem box27662_12_gram14_checked : box27662_12_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_12_gram14_run (by decide +kernel)

def box27662_12_gram12 : Tree 12 := .split 36 0xba73a7539753a982813280327032532150219840213032108273925321303210213032108521532121303210b19395412130b397a175b08398739573827391738073a75332717031 1 7 (-88877925024045) box27662_12_gram13 box27662_12_gram14
private theorem box27662_12_gram12_checked : box27662_12_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_12_gram12_run box27662_12_gram12_left_eq box27662_12_gram12_right_eq box27662_12_gram13_checked box27662_12_gram14_checked

def box27662_12_gram6 : Tree 12 := .split 11 0x50213210213032102130321095412130917382713271 3 7 (96944835079232) box27662_12_gram7 box27662_12_gram12
private theorem box27662_12_gram6_checked : box27662_12_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_12_gram6_run box27662_12_gram6_left_eq box27662_12_gram6_right_eq box27662_12_gram7_checked box27662_12_gram12_checked

private def box27662_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram5_right.bind (run row27662Orientation.signs 4 0x5174547171545471))).map Grid.toRows)
private def box27662_12_gram15_run0 : Option (Grid 12) := box27662_12_gram15_run0Rows.map Grid.ofRows
private theorem box27662_12_gram15_run0_eq : (box27662_12_gram5_right.bind (run row27662Orientation.signs 4 0x5174547171545471)) = box27662_12_gram15_run0 := by decide +kernel

private theorem box27662_12_gram15_run : box27662_12_gram5_right.bind (run row27662Orientation.signs 4 0x5174547171545471) = box27662_12_gram15_run0 :=
  box27662_12_gram15_run0_eq

def box27662_12_gram15 : Tree 12 := .close 4 0x5174547171545471
private theorem box27662_12_gram15_checked : box27662_12_gram15.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_12_gram15_run (by decide +kernel)

def box27662_12_gram5 : Tree 12 := .split 0 0x0 1 7 (-70607596018505) box27662_12_gram6 box27662_12_gram15
private theorem box27662_12_gram5_checked : box27662_12_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27662_12_gram5_run box27662_12_gram5_left_eq box27662_12_gram5_right_eq box27662_12_gram6_checked box27662_12_gram15_checked

def box27662_12_gram3 : Tree 12 := .split 1 0x5471 3 7 (74847429221411) box27662_12_gram4 box27662_12_gram5
private theorem box27662_12_gram3_checked : box27662_12_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27662_12_gram3_run box27662_12_gram3_left_eq box27662_12_gram3_right_eq box27662_12_gram4_checked box27662_12_gram5_checked

def box27662_12_gram1 : Tree 12 := .split 1 0xb387 1 7 (-114627030552552) box27662_12_gram2 box27662_12_gram3
private theorem box27662_12_gram1_checked : box27662_12_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_12_gram1_run box27662_12_gram1_left_eq box27662_12_gram1_right_eq box27662_12_gram2_checked box27662_12_gram3_checked

private def box27662_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram0_right.bind (run row27662Orientation.signs 32 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453b0524051502154904350954021305310321073957095437532755094a9849054b593975340519541502121305310b397a475327550947093957354739173a753))).map Grid.toRows)
private def box27662_12_gram16_run0 : Option (Grid 12) := box27662_12_gram16_run0Rows.map Grid.ofRows
private theorem box27662_12_gram16_run0_eq : (box27662_12_gram0_right.bind (run row27662Orientation.signs 32 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453b0524051502154904350954021305310321073957095437532755094a9849054b593975340519541502121305310b397a475327550947093957354739173a753)) = box27662_12_gram16_run0 := by decide +kernel

private def box27662_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram16_run0.bind (run row27662Orientation.signs 32 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453))).map Grid.toRows)
private def box27662_12_gram16_run32 : Option (Grid 12) := box27662_12_gram16_run32Rows.map Grid.ofRows
private theorem box27662_12_gram16_run32_eq : (box27662_12_gram16_run0.bind (run row27662Orientation.signs 32 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453)) = box27662_12_gram16_run32 := by decide +kernel

private def box27662_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram16_run32.bind (run row27662Orientation.signs 32 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba9398735473807397539053405150214350984095402130))).map Grid.toRows)
private def box27662_12_gram16_run64 : Option (Grid 12) := box27662_12_gram16_run64Rows.map Grid.ofRows
private theorem box27662_12_gram16_run64_eq : (box27662_12_gram16_run32.bind (run row27662Orientation.signs 32 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba9398735473807397539053405150214350984095402130)) = box27662_12_gram16_run64 := by decide +kernel

private def box27662_12_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_12_gram16_run64.bind (run row27662Orientation.signs 25 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba9385939873))).map Grid.toRows)
private def box27662_12_gram16_run96 : Option (Grid 12) := box27662_12_gram16_run96Rows.map Grid.ofRows
private theorem box27662_12_gram16_run96_eq : (box27662_12_gram16_run64.bind (run row27662Orientation.signs 25 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba9385939873)) = box27662_12_gram16_run96 := by decide +kernel

private theorem box27662_12_gram16_run : box27662_12_gram0_right.bind (run row27662Orientation.signs 121 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453b0524051502154904350954021305310321073957095437532755094a9849054b593975340519541502121305310b397a475327550947093957354739173a753) = box27662_12_gram16_run96 :=
  run_from_eq row27662Orientation.signs 32 89 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453b0524051502154904350954021305310321073957095437532755094a9849054b593975340519541502121305310b397a475327550947093957354739173a753 box27662_12_gram16_run0_eq (run_from_eq row27662Orientation.signs 32 57 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453 box27662_12_gram16_run32_eq (run_from_eq row27662Orientation.signs 32 25 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba9398735473807397539053405150214350984095402130 box27662_12_gram16_run64_eq (box27662_12_gram16_run96_eq)))

def box27662_12_gram16 : Tree 12 := .close 121 0x30b9b3a9a9b8b3a5a395ba75a975b09498a3a793987395405310a7b9a9b8b5a8b4a8b5977395a975a4755094ba93859398735473b0739753a4539053405150214350984095408540213053103210a7b9a9b87395a97532755094ba939873547380739753905340515021435098409540213053103210a9b873957095a975327550949873547380739053ba4340515021435098409540213053103210b497739570954375327550949054547380739753a453b0524051502154904350954021305310321073957095437532755094a9849054b593975340519541502121305310b397a475327550947093957354739173a753
private theorem box27662_12_gram16_checked : box27662_12_gram16.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box27662_12_gram16_run (by decide +kernel)

def box27662_12_gram0 : Tree 12 := .split 13 0xa4815021215071303210b572a152a05270525021439021509240 3 7 (119042240937054) box27662_12_gram1 box27662_12_gram16
private theorem box27662_12_gram0_checked : box27662_12_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_12_start = true :=
  Tree.checkToFrom_split_eq box27662_12_gram0_run box27662_12_gram0_left_eq box27662_12_gram0_right_eq box27662_12_gram1_checked box27662_12_gram16_checked

def box27662_12 : CoherenceTree 12 := .box box27662_12_gram0

theorem box27662_12_checked : box27662_12.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27662_12_gram0)
    box27662_12_start_eq box27662_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
