module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram71_right.bind (run row5674Orientation.signs 8 0xb2936032932121303210213053203210213032105062913260322130321021303296))).map Grid.toRows)
private def box5674_7_gram107_run0 : Option (Grid 12) := box5674_7_gram107_run0Rows.map Grid.ofRows
private theorem box5674_7_gram107_run0_eq : (box5674_7_gram71_right.bind (run row5674Orientation.signs 8 0xb2936032932121303210213053203210213032105062913260322130321021303296)) = box5674_7_gram107_run0 := by decide +kernel

private def box5674_7_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram107_run0.bind (run row5674Orientation.signs 8 0xb29360329321213032102130532032102130))).map Grid.toRows)
private def box5674_7_gram107_run8 : Option (Grid 12) := box5674_7_gram107_run8Rows.map Grid.ofRows
private theorem box5674_7_gram107_run8_eq : (box5674_7_gram107_run0.bind (run row5674Orientation.signs 8 0xb29360329321213032102130532032102130)) = box5674_7_gram107_run8 := by decide +kernel

private def box5674_7_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram107_run8.bind (run row5674Orientation.signs 1 0xb293))).map Grid.toRows)
private def box5674_7_gram107_run16 : Option (Grid 12) := box5674_7_gram107_run16Rows.map Grid.ofRows
private theorem box5674_7_gram107_run16_eq : (box5674_7_gram107_run8.bind (run row5674Orientation.signs 1 0xb293)) = box5674_7_gram107_run16 := by decide +kernel

private theorem box5674_7_gram107_run : box5674_7_gram71_right.bind (run row5674Orientation.signs 17 0xb2936032932121303210213053203210213032105062913260322130321021303296) = box5674_7_gram107_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb2936032932121303210213053203210213032105062913260322130321021303296 box5674_7_gram107_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb29360329321213032102130532032102130 box5674_7_gram107_run8_eq (box5674_7_gram107_run16_eq))

private def box5674_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram107_run16 0 0 7 9 (-67545793703079) false).map Grid.toRows)
private def box5674_7_gram107_left : Option (Grid 12) := box5674_7_gram107_leftRows.map Grid.ofRows
private theorem box5674_7_gram107_left_eq : splitChild? row5674Orientation.signs box5674_7_gram107_run16 0 0 7 9 (-67545793703079) false = box5674_7_gram107_left := by decide +kernel

private def box5674_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram107_run16 0 0 7 9 (-67545793703079) true).map Grid.toRows)
private def box5674_7_gram107_right : Option (Grid 12) := box5674_7_gram107_rightRows.map Grid.ofRows
private theorem box5674_7_gram107_right_eq : splitChild? row5674Orientation.signs box5674_7_gram107_run16 0 0 7 9 (-67545793703079) true = box5674_7_gram107_right := by decide +kernel

private theorem box5674_7_gram108_run : box5674_7_gram107_left.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram107_left :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram107_left

private def box5674_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram107_left 0 0 1 9 (71912228843486) false).map Grid.toRows)
private def box5674_7_gram108_left : Option (Grid 12) := box5674_7_gram108_leftRows.map Grid.ofRows
private theorem box5674_7_gram108_left_eq : splitChild? row5674Orientation.signs box5674_7_gram107_left 0 0 1 9 (71912228843486) false = box5674_7_gram108_left := by decide +kernel

private def box5674_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram107_left 0 0 1 9 (71912228843486) true).map Grid.toRows)
private def box5674_7_gram108_right : Option (Grid 12) := box5674_7_gram108_rightRows.map Grid.ofRows
private theorem box5674_7_gram108_right_eq : splitChild? row5674Orientation.signs box5674_7_gram107_left 0 0 1 9 (71912228843486) true = box5674_7_gram108_right := by decide +kernel

private def box5674_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram108_left.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b9329321759095b6b2939063b93291329321))).map Grid.toRows)
private def box5674_7_gram109_run0 : Option (Grid 12) := box5674_7_gram109_run0Rows.map Grid.ofRows
private theorem box5674_7_gram109_run0_eq : (box5674_7_gram108_left.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b9329321759095b6b2939063b93291329321)) = box5674_7_gram109_run0 := by decide +kernel

private def box5674_7_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run0.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b932))).map Grid.toRows)
private def box5674_7_gram109_run8 : Option (Grid 12) := box5674_7_gram109_run8Rows.map Grid.ofRows
private theorem box5674_7_gram109_run8_eq : (box5674_7_gram109_run0.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b932)) = box5674_7_gram109_run8 := by decide +kernel

private def box5674_7_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run8.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b9327590))).map Grid.toRows)
private def box5674_7_gram109_run16 : Option (Grid 12) := box5674_7_gram109_run16Rows.map Grid.ofRows
private theorem box5674_7_gram109_run16_eq : (box5674_7_gram109_run8.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b9327590)) = box5674_7_gram109_run16 := by decide +kernel

private def box5674_7_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run16.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a7))).map Grid.toRows)
private def box5674_7_gram109_run24 : Option (Grid 12) := box5674_7_gram109_run24Rows.map Grid.ofRows
private theorem box5674_7_gram109_run24_eq : (box5674_7_gram109_run16.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a7)) = box5674_7_gram109_run24 := by decide +kernel

private def box5674_7_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run24.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a7))).map Grid.toRows)
private def box5674_7_gram109_run32 : Option (Grid 12) := box5674_7_gram109_run32Rows.map Grid.ofRows
private theorem box5674_7_gram109_run32_eq : (box5674_7_gram109_run24.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a7)) = box5674_7_gram109_run32 := by decide +kernel

private def box5674_7_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run32.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072))).map Grid.toRows)
private def box5674_7_gram109_run40 : Option (Grid 12) := box5674_7_gram109_run40Rows.map Grid.ofRows
private theorem box5674_7_gram109_run40_eq : (box5674_7_gram109_run32.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072)) = box5674_7_gram109_run40 := by decide +kernel

private def box5674_7_gram109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run40.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5))).map Grid.toRows)
private def box5674_7_gram109_run48 : Option (Grid 12) := box5674_7_gram109_run48Rows.map Grid.ofRows
private theorem box5674_7_gram109_run48_eq : (box5674_7_gram109_run40.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5)) = box5674_7_gram109_run48 := by decide +kernel

private def box5674_7_gram109_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run48.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b390727590))).map Grid.toRows)
private def box5674_7_gram109_run56 : Option (Grid 12) := box5674_7_gram109_run56Rows.map Grid.ofRows
private theorem box5674_7_gram109_run56_eq : (box5674_7_gram109_run48.bind (run row5674Orientation.signs 8 0x53a795b39072759053a772a5a29595b390727590)) = box5674_7_gram109_run56 := by decide +kernel

private def box5674_7_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_run56.bind (run row5674Orientation.signs 2 0x53a795b3))).map Grid.toRows)
private def box5674_7_gram109_run64 : Option (Grid 12) := box5674_7_gram109_run64Rows.map Grid.ofRows
private theorem box5674_7_gram109_run64_eq : (box5674_7_gram109_run56.bind (run row5674Orientation.signs 2 0x53a795b3)) = box5674_7_gram109_run64 := by decide +kernel

private theorem box5674_7_gram109_run : box5674_7_gram108_left.bind (run row5674Orientation.signs 66 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b9329321759095b6b2939063b93291329321) = box5674_7_gram109_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b9329321759095b6b2939063b93291329321 box5674_7_gram109_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b932 box5674_7_gram109_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b9327590 box5674_7_gram109_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a7 box5674_7_gram109_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a7 box5674_7_gram109_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072 box5674_7_gram109_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5 box5674_7_gram109_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x53a795b39072759053a772a5a29595b390727590 box5674_7_gram109_run56_eq (box5674_7_gram109_run64_eq))))))))

private def box5674_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram109_run64 0 0 7 9 (-90745389818229) false).map Grid.toRows)
private def box5674_7_gram109_left : Option (Grid 12) := box5674_7_gram109_leftRows.map Grid.ofRows
private theorem box5674_7_gram109_left_eq : splitChild? row5674Orientation.signs box5674_7_gram109_run64 0 0 7 9 (-90745389818229) false = box5674_7_gram109_left := by decide +kernel

private def box5674_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram109_run64 0 0 7 9 (-90745389818229) true).map Grid.toRows)
private def box5674_7_gram109_right : Option (Grid 12) := box5674_7_gram109_rightRows.map Grid.ofRows
private theorem box5674_7_gram109_right_eq : splitChild? row5674Orientation.signs box5674_7_gram109_run64 0 0 7 9 (-90745389818229) true = box5674_7_gram109_right := by decide +kernel

private def box5674_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_left.bind (run row5674Orientation.signs 8 0x72a5759353b25320a2973297509772a5a29595b37590))).map Grid.toRows)
private def box5674_7_gram110_run0 : Option (Grid 12) := box5674_7_gram110_run0Rows.map Grid.ofRows
private theorem box5674_7_gram110_run0_eq : (box5674_7_gram109_left.bind (run row5674Orientation.signs 8 0x72a5759353b25320a2973297509772a5a29595b37590)) = box5674_7_gram110_run0 := by decide +kernel

private def box5674_7_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram110_run0.bind (run row5674Orientation.signs 3 0x72a5759353b2))).map Grid.toRows)
private def box5674_7_gram110_run8 : Option (Grid 12) := box5674_7_gram110_run8Rows.map Grid.ofRows
private theorem box5674_7_gram110_run8_eq : (box5674_7_gram110_run0.bind (run row5674Orientation.signs 3 0x72a5759353b2)) = box5674_7_gram110_run8 := by decide +kernel

private theorem box5674_7_gram110_run : box5674_7_gram109_left.bind (run row5674Orientation.signs 11 0x72a5759353b25320a2973297509772a5a29595b37590) = box5674_7_gram110_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x72a5759353b25320a2973297509772a5a29595b37590 box5674_7_gram110_run0_eq (box5674_7_gram110_run8_eq)

def box5674_7_gram110 : Tree 12 := .close 11 0x72a5759353b25320a2973297509772a5a29595b37590
private theorem box5674_7_gram110_checked : box5674_7_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram109_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram110_run (by decide +kernel)

private def box5674_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram109_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3759372935320a297329750977293))).map Grid.toRows)
private def box5674_7_gram111_run0 : Option (Grid 12) := box5674_7_gram111_run0Rows.map Grid.ofRows
private theorem box5674_7_gram111_run0_eq : (box5674_7_gram109_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3759372935320a297329750977293)) = box5674_7_gram111_run0 := by decide +kernel

private def box5674_7_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram111_run0.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_7_gram111_run8 : Option (Grid 12) := box5674_7_gram111_run8Rows.map Grid.ofRows
private theorem box5674_7_gram111_run8_eq : (box5674_7_gram111_run0.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_7_gram111_run8 := by decide +kernel

private theorem box5674_7_gram111_run : box5674_7_gram109_right.bind (run row5674Orientation.signs 10 0x72a5a29595b3759372935320a297329750977293) = box5674_7_gram111_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72a5a29595b3759372935320a297329750977293 box5674_7_gram111_run0_eq (box5674_7_gram111_run8_eq)

def box5674_7_gram111 : Tree 12 := .close 10 0x72a5a29595b3759372935320a297329750977293
private theorem box5674_7_gram111_checked : box5674_7_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram109_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram111_run (by decide +kernel)

def box5674_7_gram109 : Tree 12 := .split 66 0x53a795b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a5a29595b39072759053a772a595b39072759053a772a5a29595b39072759053a772a5a29595b3759053a795b3759053a795b3a2b3ba93759053a795b3b932759053a7a39795b6b396b29372939063b9329321759095b6b2939063b93291329321 7 9 (-90745389818229) box5674_7_gram110 box5674_7_gram111
private theorem box5674_7_gram109_checked : box5674_7_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram108_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram109_run box5674_7_gram109_left_eq box5674_7_gram109_right_eq box5674_7_gram110_checked box5674_7_gram111_checked

private theorem box5674_7_gram112_run : box5674_7_gram108_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram108_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram108_right

private def box5674_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram108_right 0 0 3 9 (-97576697847667) false).map Grid.toRows)
private def box5674_7_gram112_left : Option (Grid 12) := box5674_7_gram112_leftRows.map Grid.ofRows
private theorem box5674_7_gram112_left_eq : splitChild? row5674Orientation.signs box5674_7_gram108_right 0 0 3 9 (-97576697847667) false = box5674_7_gram112_left := by decide +kernel

private def box5674_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram108_right 0 0 3 9 (-97576697847667) true).map Grid.toRows)
private def box5674_7_gram112_right : Option (Grid 12) := box5674_7_gram112_rightRows.map Grid.ofRows
private theorem box5674_7_gram112_right_eq : splitChild? row5674Orientation.signs box5674_7_gram108_right 0 0 3 9 (-97576697847667) true = box5674_7_gram112_right := by decide +kernel

private def box5674_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram112_left.bind (run row5674Orientation.signs 8 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430b396b162b062b9324091b29390634391))).map Grid.toRows)
private def box5674_7_gram113_run0 : Option (Grid 12) := box5674_7_gram113_run0Rows.map Grid.ofRows
private theorem box5674_7_gram113_run0_eq : (box5674_7_gram112_left.bind (run row5674Orientation.signs 8 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430b396b162b062b9324091b29390634391)) = box5674_7_gram113_run0 := by decide +kernel

private def box5674_7_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram113_run0.bind (run row5674Orientation.signs 8 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430))).map Grid.toRows)
private def box5674_7_gram113_run8 : Option (Grid 12) := box5674_7_gram113_run8Rows.map Grid.ofRows
private theorem box5674_7_gram113_run8_eq : (box5674_7_gram113_run0.bind (run row5674Orientation.signs 8 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430)) = box5674_7_gram113_run8 := by decide +kernel

private def box5674_7_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram113_run8.bind (run row5674Orientation.signs 8 0xb194b162b261b941b921b430b194b162))).map Grid.toRows)
private def box5674_7_gram113_run16 : Option (Grid 12) := box5674_7_gram113_run16Rows.map Grid.ofRows
private theorem box5674_7_gram113_run16_eq : (box5674_7_gram113_run8.bind (run row5674Orientation.signs 8 0xb194b162b261b941b921b430b194b162)) = box5674_7_gram113_run16 := by decide +kernel

private theorem box5674_7_gram113_run : box5674_7_gram112_left.bind (run row5674Orientation.signs 24 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430b396b162b062b9324091b29390634391) = box5674_7_gram113_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430b396b162b062b9324091b29390634391 box5674_7_gram113_run0_eq (run_from_eq row5674Orientation.signs 8 8 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430 box5674_7_gram113_run8_eq (box5674_7_gram113_run16_eq))

def box5674_7_gram113 : Tree 12 := .close 24 0xb194b162b261b941b921b430b194b162b291b031b9214021b19442914290b430b396b162b062b9324091b29390634391
private theorem box5674_7_gram113_checked : box5674_7_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram113_run (by decide +kernel)

private def box5674_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram112_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b2a39795b653963296ba93b293b932))).map Grid.toRows)
private def box5674_7_gram114_run0 : Option (Grid 12) := box5674_7_gram114_run0Rows.map Grid.ofRows
private theorem box5674_7_gram114_run0_eq : (box5674_7_gram112_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b2a39795b653963296ba93b293b932)) = box5674_7_gram114_run0 := by decide +kernel

private def box5674_7_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram114_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b375937293))).map Grid.toRows)
private def box5674_7_gram114_run8 : Option (Grid 12) := box5674_7_gram114_run8Rows.map Grid.ofRows
private theorem box5674_7_gram114_run8_eq : (box5674_7_gram114_run0.bind (run row5674Orientation.signs 5 0x72a5a295a2b375937293)) = box5674_7_gram114_run8 := by decide +kernel

private theorem box5674_7_gram114_run : box5674_7_gram112_right.bind (run row5674Orientation.signs 13 0x72a5a295a2b37593729353b2a39795b653963296ba93b293b932) = box5674_7_gram114_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5a295a2b37593729353b2a39795b653963296ba93b293b932 box5674_7_gram114_run0_eq (box5674_7_gram114_run8_eq)

def box5674_7_gram114 : Tree 12 := .close 13 0x72a5a295a2b37593729353b2a39795b653963296ba93b293b932
private theorem box5674_7_gram114_checked : box5674_7_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram114_run (by decide +kernel)

def box5674_7_gram112 : Tree 12 := .split 0 0x0 3 9 (-97576697847667) box5674_7_gram113 box5674_7_gram114
private theorem box5674_7_gram112_checked : box5674_7_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram112_run box5674_7_gram112_left_eq box5674_7_gram112_right_eq box5674_7_gram113_checked box5674_7_gram114_checked

def box5674_7_gram108 : Tree 12 := .split 0 0x0 1 9 (71912228843486) box5674_7_gram109 box5674_7_gram112
private theorem box5674_7_gram108_checked : box5674_7_gram108.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram107_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram108_run box5674_7_gram108_left_eq box5674_7_gram108_right_eq box5674_7_gram109_checked box5674_7_gram112_checked

private theorem box5674_7_gram115_run : box5674_7_gram107_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram107_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram107_right

private def box5674_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram107_right 0 0 1 9 (71912228843486) false).map Grid.toRows)
private def box5674_7_gram115_left : Option (Grid 12) := box5674_7_gram115_leftRows.map Grid.ofRows
private theorem box5674_7_gram115_left_eq : splitChild? row5674Orientation.signs box5674_7_gram107_right 0 0 1 9 (71912228843486) false = box5674_7_gram115_left := by decide +kernel

private def box5674_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram107_right 0 0 1 9 (71912228843486) true).map Grid.toRows)
private def box5674_7_gram115_right : Option (Grid 12) := box5674_7_gram115_rightRows.map Grid.ofRows
private theorem box5674_7_gram115_right_eq : splitChild? row5674Orientation.signs box5674_7_gram107_right 0 0 1 9 (71912228843486) true = box5674_7_gram115_right := by decide +kernel

private def box5674_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram115_left.bind (run row5674Orientation.signs 7 0x95b6b396769390739063b9329321))).map Grid.toRows)
private def box5674_7_gram116_run0 : Option (Grid 12) := box5674_7_gram116_run0Rows.map Grid.ofRows
private theorem box5674_7_gram116_run0_eq : (box5674_7_gram115_left.bind (run row5674Orientation.signs 7 0x95b6b396769390739063b9329321)) = box5674_7_gram116_run0 := by decide +kernel

private theorem box5674_7_gram116_run : box5674_7_gram115_left.bind (run row5674Orientation.signs 7 0x95b6b396769390739063b9329321) = box5674_7_gram116_run0 :=
  box5674_7_gram116_run0_eq

private def box5674_7_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram116_run0 0 0 7 9 (-44346197587930) false).map Grid.toRows)
private def box5674_7_gram116_left : Option (Grid 12) := box5674_7_gram116_leftRows.map Grid.ofRows
private theorem box5674_7_gram116_left_eq : splitChild? row5674Orientation.signs box5674_7_gram116_run0 0 0 7 9 (-44346197587930) false = box5674_7_gram116_left := by decide +kernel

private def box5674_7_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram116_run0 0 0 7 9 (-44346197587930) true).map Grid.toRows)
private def box5674_7_gram116_right : Option (Grid 12) := box5674_7_gram116_rightRows.map Grid.ofRows
private theorem box5674_7_gram116_right_eq : splitChild? row5674Orientation.signs box5674_7_gram116_run0 0 0 7 9 (-44346197587930) true = box5674_7_gram116_right := by decide +kernel

private def box5674_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram116_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293a291759095b3a17391735062532065a753a7a697a3975097719676937590))).map Grid.toRows)
private def box5674_7_gram117_run0 : Option (Grid 12) := box5674_7_gram117_run0Rows.map Grid.ofRows
private theorem box5674_7_gram117_run0_eq : (box5674_7_gram116_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293a291759095b3a17391735062532065a753a7a697a3975097719676937590)) = box5674_7_gram117_run0 := by decide +kernel

private def box5674_7_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram117_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293a291759095b3a173917350625320))).map Grid.toRows)
private def box5674_7_gram117_run8 : Option (Grid 12) := box5674_7_gram117_run8Rows.map Grid.ofRows
private theorem box5674_7_gram117_run8_eq : (box5674_7_gram117_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a2957293a291759095b3a173917350625320)) = box5674_7_gram117_run8 := by decide +kernel

private def box5674_7_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram117_run8.bind (run row5674Orientation.signs 5 0x32103297219772a5a295))).map Grid.toRows)
private def box5674_7_gram117_run16 : Option (Grid 12) := box5674_7_gram117_run16Rows.map Grid.ofRows
private theorem box5674_7_gram117_run16_eq : (box5674_7_gram117_run8.bind (run row5674Orientation.signs 5 0x32103297219772a5a295)) = box5674_7_gram117_run16 := by decide +kernel

private theorem box5674_7_gram117_run : box5674_7_gram116_left.bind (run row5674Orientation.signs 21 0x32103297219772a5a2957293a291759095b3a17391735062532065a753a7a697a3975097719676937590) = box5674_7_gram117_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x32103297219772a5a2957293a291759095b3a17391735062532065a753a7a697a3975097719676937590 box5674_7_gram117_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x32103297219772a5a2957293a291759095b3a173917350625320 box5674_7_gram117_run8_eq (box5674_7_gram117_run16_eq))

def box5674_7_gram117 : Tree 12 := .close 21 0x32103297219772a5a2957293a291759095b3a17391735062532065a753a7a697a3975097719676937590
private theorem box5674_7_gram117_checked : box5674_7_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram116_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram117_run (by decide +kernel)

private def box5674_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram116_right.bind (run row5674Orientation.signs 8 0xb78474917490b4304310b487b073b06240917431903174b8b796719691769076907371927691))).map Grid.toRows)
private def box5674_7_gram118_run0 : Option (Grid 12) := box5674_7_gram118_run0Rows.map Grid.ofRows
private theorem box5674_7_gram118_run0_eq : (box5674_7_gram116_right.bind (run row5674Orientation.signs 8 0xb78474917490b4304310b487b073b06240917431903174b8b796719691769076907371927691)) = box5674_7_gram118_run0 := by decide +kernel

private def box5674_7_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram118_run0.bind (run row5674Orientation.signs 8 0xb78474917490b4304310b487b073b062409174319031))).map Grid.toRows)
private def box5674_7_gram118_run8 : Option (Grid 12) := box5674_7_gram118_run8Rows.map Grid.ofRows
private theorem box5674_7_gram118_run8_eq : (box5674_7_gram118_run0.bind (run row5674Orientation.signs 8 0xb78474917490b4304310b487b073b062409174319031)) = box5674_7_gram118_run8 := by decide +kernel

private def box5674_7_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram118_run8.bind (run row5674Orientation.signs 3 0xb78474917490))).map Grid.toRows)
private def box5674_7_gram118_run16 : Option (Grid 12) := box5674_7_gram118_run16Rows.map Grid.ofRows
private theorem box5674_7_gram118_run16_eq : (box5674_7_gram118_run8.bind (run row5674Orientation.signs 3 0xb78474917490)) = box5674_7_gram118_run16 := by decide +kernel

private theorem box5674_7_gram118_run : box5674_7_gram116_right.bind (run row5674Orientation.signs 19 0xb78474917490b4304310b487b073b06240917431903174b8b796719691769076907371927691) = box5674_7_gram118_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0xb78474917490b4304310b487b073b06240917431903174b8b796719691769076907371927691 box5674_7_gram118_run0_eq (run_from_eq row5674Orientation.signs 8 3 0xb78474917490b4304310b487b073b062409174319031 box5674_7_gram118_run8_eq (box5674_7_gram118_run16_eq))

def box5674_7_gram118 : Tree 12 := .close 19 0xb78474917490b4304310b487b073b06240917431903174b8b796719691769076907371927691
private theorem box5674_7_gram118_checked : box5674_7_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram116_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram118_run (by decide +kernel)

def box5674_7_gram116 : Tree 12 := .split 7 0x95b6b396769390739063b9329321 7 9 (-44346197587930) box5674_7_gram117 box5674_7_gram118
private theorem box5674_7_gram116_checked : box5674_7_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram115_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram116_run box5674_7_gram116_left_eq box5674_7_gram116_right_eq box5674_7_gram117_checked box5674_7_gram118_checked

private theorem box5674_7_gram119_run : box5674_7_gram115_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram115_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram115_right

private def box5674_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram115_right 0 0 3 9 (-97576697847667) false).map Grid.toRows)
private def box5674_7_gram119_left : Option (Grid 12) := box5674_7_gram119_leftRows.map Grid.ofRows
private theorem box5674_7_gram119_left_eq : splitChild? row5674Orientation.signs box5674_7_gram115_right 0 0 3 9 (-97576697847667) false = box5674_7_gram119_left := by decide +kernel

private def box5674_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram115_right 0 0 3 9 (-97576697847667) true).map Grid.toRows)
private def box5674_7_gram119_right : Option (Grid 12) := box5674_7_gram119_rightRows.map Grid.ofRows
private theorem box5674_7_gram119_right_eq : splitChild? row5674Orientation.signs box5674_7_gram115_right 0 0 3 9 (-97576697847667) true = box5674_7_gram119_right := by decide +kernel

private def box5674_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram119_left.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291749042904210b9324091b7967693b29372939063b932))).map Grid.toRows)
private def box5674_7_gram120_run0 : Option (Grid 12) := box5674_7_gram120_run0Rows.map Grid.ofRows
private theorem box5674_7_gram120_run0_eq : (box5674_7_gram119_left.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291749042904210b9324091b7967693b29372939063b932)) = box5674_7_gram120_run0 := by decide +kernel

private def box5674_7_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram120_run0.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291749042904210))).map Grid.toRows)
private def box5674_7_gram120_run8 : Option (Grid 12) := box5674_7_gram120_run8Rows.map Grid.ofRows
private theorem box5674_7_gram120_run8_eq : (box5674_7_gram120_run0.bind (run row5674Orientation.signs 8 0x42104297409774b8b49664924291749042904210)) = box5674_7_gram120_run8 := by decide +kernel

private def box5674_7_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram120_run8.bind (run row5674Orientation.signs 2 0x42104297))).map Grid.toRows)
private def box5674_7_gram120_run16 : Option (Grid 12) := box5674_7_gram120_run16Rows.map Grid.ofRows
private theorem box5674_7_gram120_run16_eq : (box5674_7_gram120_run8.bind (run row5674Orientation.signs 2 0x42104297)) = box5674_7_gram120_run16 := by decide +kernel

private theorem box5674_7_gram120_run : box5674_7_gram119_left.bind (run row5674Orientation.signs 18 0x42104297409774b8b49664924291749042904210b9324091b7967693b29372939063b932) = box5674_7_gram120_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x42104297409774b8b49664924291749042904210b9324091b7967693b29372939063b932 box5674_7_gram120_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x42104297409774b8b49664924291749042904210 box5674_7_gram120_run8_eq (box5674_7_gram120_run16_eq))

def box5674_7_gram120 : Tree 12 := .close 18 0x42104297409774b8b49664924291749042904210b9324091b7967693b29372939063b932
private theorem box5674_7_gram120_checked : box5674_7_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram119_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram120_run (by decide +kernel)

private def box5674_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram119_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b37593906353b2b062b9326032932121305396329695b3b2939263b932))).map Grid.toRows)
private def box5674_7_gram121_run0 : Option (Grid 12) := box5674_7_gram121_run0Rows.map Grid.ofRows
private theorem box5674_7_gram121_run0_eq : (box5674_7_gram119_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b37593906353b2b062b9326032932121305396329695b3b2939263b932)) = box5674_7_gram121_run0 := by decide +kernel

private def box5674_7_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram121_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b37593906353b2b062b9326032))).map Grid.toRows)
private def box5674_7_gram121_run8 : Option (Grid 12) := box5674_7_gram121_run8Rows.map Grid.ofRows
private theorem box5674_7_gram121_run8_eq : (box5674_7_gram121_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b37593906353b2b062b9326032)) = box5674_7_gram121_run8 := by decide +kernel

private def box5674_7_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram121_run8.bind (run row5674Orientation.signs 4 0x6052603265b03210))).map Grid.toRows)
private def box5674_7_gram121_run16 : Option (Grid 12) := box5674_7_gram121_run16Rows.map Grid.ofRows
private theorem box5674_7_gram121_run16_eq : (box5674_7_gram121_run8.bind (run row5674Orientation.signs 4 0x6052603265b03210)) = box5674_7_gram121_run16 := by decide +kernel

private theorem box5674_7_gram121_run : box5674_7_gram119_right.bind (run row5674Orientation.signs 20 0x6052603265b03210509795b37593906353b2b062b9326032932121305396329695b3b2939263b932) = box5674_7_gram121_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x6052603265b03210509795b37593906353b2b062b9326032932121305396329695b3b2939263b932 box5674_7_gram121_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x6052603265b03210509795b37593906353b2b062b9326032 box5674_7_gram121_run8_eq (box5674_7_gram121_run16_eq))

def box5674_7_gram121 : Tree 12 := .close 20 0x6052603265b03210509795b37593906353b2b062b9326032932121305396329695b3b2939263b932
private theorem box5674_7_gram121_checked : box5674_7_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram121_run (by decide +kernel)

def box5674_7_gram119 : Tree 12 := .split 0 0x0 3 9 (-97576697847667) box5674_7_gram120 box5674_7_gram121
private theorem box5674_7_gram119_checked : box5674_7_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram119_run box5674_7_gram119_left_eq box5674_7_gram119_right_eq box5674_7_gram120_checked box5674_7_gram121_checked

def box5674_7_gram115 : Tree 12 := .split 0 0x0 1 9 (71912228843486) box5674_7_gram116 box5674_7_gram119
private theorem box5674_7_gram115_checked : box5674_7_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram107_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram115_run box5674_7_gram115_left_eq box5674_7_gram115_right_eq box5674_7_gram116_checked box5674_7_gram119_checked

def box5674_7_gram107 : Tree 12 := .split 17 0xb2936032932121303210213053203210213032105062913260322130321021303296 7 9 (-67545793703079) box5674_7_gram108 box5674_7_gram115
theorem box5674_7_gram107_checked : box5674_7_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram107_run box5674_7_gram107_left_eq box5674_7_gram107_right_eq box5674_7_gram108_checked box5674_7_gram115_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
