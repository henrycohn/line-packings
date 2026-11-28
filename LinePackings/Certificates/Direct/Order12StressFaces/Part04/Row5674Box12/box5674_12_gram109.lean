module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram59_right.bind (run row5674Orientation.signs 8 0x603221305320321021303210213032105062603293212130321021303296))).map Grid.toRows)
private def box5674_12_gram109_run0 : Option (Grid 12) := box5674_12_gram109_run0Rows.map Grid.ofRows
private theorem box5674_12_gram109_run0_eq : (box5674_12_gram59_right.bind (run row5674Orientation.signs 8 0x603221305320321021303210213032105062603293212130321021303296)) = box5674_12_gram109_run0 := by decide +kernel

private def box5674_12_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram109_run0.bind (run row5674Orientation.signs 7 0x6032213053203210213032102130))).map Grid.toRows)
private def box5674_12_gram109_run8 : Option (Grid 12) := box5674_12_gram109_run8Rows.map Grid.ofRows
private theorem box5674_12_gram109_run8_eq : (box5674_12_gram109_run0.bind (run row5674Orientation.signs 7 0x6032213053203210213032102130)) = box5674_12_gram109_run8 := by decide +kernel

private theorem box5674_12_gram109_run : box5674_12_gram59_right.bind (run row5674Orientation.signs 15 0x603221305320321021303210213032105062603293212130321021303296) = box5674_12_gram109_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x603221305320321021303210213032105062603293212130321021303296 box5674_12_gram109_run0_eq (box5674_12_gram109_run8_eq)

private def box5674_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram109_run8 0 0 7 9 (-72088758595504) false).map Grid.toRows)
private def box5674_12_gram109_left : Option (Grid 12) := box5674_12_gram109_leftRows.map Grid.ofRows
private theorem box5674_12_gram109_left_eq : splitChild? row5674Orientation.signs box5674_12_gram109_run8 0 0 7 9 (-72088758595504) false = box5674_12_gram109_left := by decide +kernel

private def box5674_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram109_run8 0 0 7 9 (-72088758595504) true).map Grid.toRows)
private def box5674_12_gram109_right : Option (Grid 12) := box5674_12_gram109_rightRows.map Grid.ofRows
private theorem box5674_12_gram109_right_eq : splitChild? row5674Orientation.signs box5674_12_gram109_run8 0 0 7 9 (-72088758595504) true = box5674_12_gram109_right := by decide +kernel

private def box5674_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram109_left.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_12_gram110_run0 : Option (Grid 12) := box5674_12_gram110_run0Rows.map Grid.ofRows
private theorem box5674_12_gram110_run0_eq : (box5674_12_gram109_left.bind (run row5674Orientation.signs 1 0xa397)) = box5674_12_gram110_run0 := by decide +kernel

private theorem box5674_12_gram110_run : box5674_12_gram109_left.bind (run row5674Orientation.signs 1 0xa397) = box5674_12_gram110_run0 :=
  box5674_12_gram110_run0_eq

private def box5674_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram110_run0 0 0 1 9 (70413143799421) false).map Grid.toRows)
private def box5674_12_gram110_left : Option (Grid 12) := box5674_12_gram110_leftRows.map Grid.ofRows
private theorem box5674_12_gram110_left_eq : splitChild? row5674Orientation.signs box5674_12_gram110_run0 0 0 1 9 (70413143799421) false = box5674_12_gram110_left := by decide +kernel

private def box5674_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram110_run0 0 0 1 9 (70413143799421) true).map Grid.toRows)
private def box5674_12_gram110_right : Option (Grid 12) := box5674_12_gram110_rightRows.map Grid.ofRows
private theorem box5674_12_gram110_right_eq : splitChild? row5674Orientation.signs box5674_12_gram110_run0 0 0 1 9 (70413143799421) true = box5674_12_gram110_right := by decide +kernel

private def box5674_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram110_left.bind (run row5674Orientation.signs 8 0x72a595b6b3969063b9329321b29391329321))).map Grid.toRows)
private def box5674_12_gram111_run0 : Option (Grid 12) := box5674_12_gram111_run0Rows.map Grid.ofRows
private theorem box5674_12_gram111_run0_eq : (box5674_12_gram110_left.bind (run row5674Orientation.signs 8 0x72a595b6b3969063b9329321b29391329321)) = box5674_12_gram111_run0 := by decide +kernel

private def box5674_12_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram111_run0.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_12_gram111_run8 : Option (Grid 12) := box5674_12_gram111_run8Rows.map Grid.ofRows
private theorem box5674_12_gram111_run8_eq : (box5674_12_gram111_run0.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_12_gram111_run8 := by decide +kernel

private theorem box5674_12_gram111_run : box5674_12_gram110_left.bind (run row5674Orientation.signs 9 0x72a595b6b3969063b9329321b29391329321) = box5674_12_gram111_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x72a595b6b3969063b9329321b29391329321 box5674_12_gram111_run0_eq (box5674_12_gram111_run8_eq)

private def box5674_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram111_run8 0 0 7 9 (-94839057151027) false).map Grid.toRows)
private def box5674_12_gram111_left : Option (Grid 12) := box5674_12_gram111_leftRows.map Grid.ofRows
private theorem box5674_12_gram111_left_eq : splitChild? row5674Orientation.signs box5674_12_gram111_run8 0 0 7 9 (-94839057151027) false = box5674_12_gram111_left := by decide +kernel

private def box5674_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram111_run8 0 0 7 9 (-94839057151027) true).map Grid.toRows)
private def box5674_12_gram111_right : Option (Grid 12) := box5674_12_gram111_rightRows.map Grid.ofRows
private theorem box5674_12_gram111_right_eq : splitChild? row5674Orientation.signs box5674_12_gram111_run8 0 0 7 9 (-94839057151027) true = box5674_12_gram111_right := by decide +kernel

private theorem box5674_12_gram112_run : box5674_12_gram111_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram111_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram111_left

private def box5674_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram111_left 0 0 1 9 (51974598483952) false).map Grid.toRows)
private def box5674_12_gram112_left : Option (Grid 12) := box5674_12_gram112_leftRows.map Grid.ofRows
private theorem box5674_12_gram112_left_eq : splitChild? row5674Orientation.signs box5674_12_gram111_left 0 0 1 9 (51974598483952) false = box5674_12_gram112_left := by decide +kernel

private def box5674_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram111_left 0 0 1 9 (51974598483952) true).map Grid.toRows)
private def box5674_12_gram112_right : Option (Grid 12) := box5674_12_gram112_rightRows.map Grid.ofRows
private theorem box5674_12_gram112_right_eq : splitChild? row5674Orientation.signs box5674_12_gram111_left 0 0 1 9 (51974598483952) true = box5674_12_gram112_right := by decide +kernel

private def box5674_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram112_left.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_12_gram113_run0 : Option (Grid 12) := box5674_12_gram113_run0Rows.map Grid.ofRows
private theorem box5674_12_gram113_run0_eq : (box5674_12_gram112_left.bind (run row5674Orientation.signs 1 0x9231)) = box5674_12_gram113_run0 := by decide +kernel

private theorem box5674_12_gram113_run : box5674_12_gram112_left.bind (run row5674Orientation.signs 1 0x9231) = box5674_12_gram113_run0 :=
  box5674_12_gram113_run0_eq

def box5674_12_gram113 : Tree 12 := .close 1 0x9231
private theorem box5674_12_gram113_checked : box5674_12_gram113.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram113_run (by decide +kernel)

private def box5674_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram112_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_12_gram114_run0 : Option (Grid 12) := box5674_12_gram114_run0Rows.map Grid.ofRows
private theorem box5674_12_gram114_run0_eq : (box5674_12_gram112_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_12_gram114_run0 := by decide +kernel

private theorem box5674_12_gram114_run : box5674_12_gram112_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_12_gram114_run0 :=
  box5674_12_gram114_run0_eq

private def box5674_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram114_run0 0 0 3 9 (-114562471701376) false).map Grid.toRows)
private def box5674_12_gram114_left : Option (Grid 12) := box5674_12_gram114_leftRows.map Grid.ofRows
private theorem box5674_12_gram114_left_eq : splitChild? row5674Orientation.signs box5674_12_gram114_run0 0 0 3 9 (-114562471701376) false = box5674_12_gram114_left := by decide +kernel

private def box5674_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram114_run0 0 0 3 9 (-114562471701376) true).map Grid.toRows)
private def box5674_12_gram114_right : Option (Grid 12) := box5674_12_gram114_rightRows.map Grid.ofRows
private theorem box5674_12_gram114_right_eq : splitChild? row5674Orientation.signs box5674_12_gram114_run0 0 0 3 9 (-114562471701376) true = box5674_12_gram114_right := by decide +kernel

private def box5674_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram114_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32759095bab396a295a2b3ba9372939063))).map Grid.toRows)
private def box5674_12_gram115_run0 : Option (Grid 12) := box5674_12_gram115_run0Rows.map Grid.ofRows
private theorem box5674_12_gram115_run0_eq : (box5674_12_gram114_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32759095bab396a295a2b3ba9372939063)) = box5674_12_gram115_run0 := by decide +kernel

private def box5674_12_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram115_run0.bind (run row5674Orientation.signs 4 0x72a5a295a2b3ba32))).map Grid.toRows)
private def box5674_12_gram115_run8 : Option (Grid 12) := box5674_12_gram115_run8Rows.map Grid.ofRows
private theorem box5674_12_gram115_run8_eq : (box5674_12_gram115_run0.bind (run row5674Orientation.signs 4 0x72a5a295a2b3ba32)) = box5674_12_gram115_run8 := by decide +kernel

private theorem box5674_12_gram115_run : box5674_12_gram114_left.bind (run row5674Orientation.signs 12 0x72a5a295a2b3ba32759095bab396a295a2b3ba9372939063) = box5674_12_gram115_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x72a5a295a2b3ba32759095bab396a295a2b3ba9372939063 box5674_12_gram115_run0_eq (box5674_12_gram115_run8_eq)

def box5674_12_gram115 : Tree 12 := .close 12 0x72a5a295a2b3ba32759095bab396a295a2b3ba9372939063
private theorem box5674_12_gram115_checked : box5674_12_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram114_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram115_run (by decide +kernel)

private def box5674_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram114_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_12_gram116_run0 : Option (Grid 12) := box5674_12_gram116_run0Rows.map Grid.ofRows
private theorem box5674_12_gram116_run0_eq : (box5674_12_gram114_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_12_gram116_run0 := by decide +kernel

private theorem box5674_12_gram116_run : box5674_12_gram114_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_12_gram116_run0 :=
  box5674_12_gram116_run0_eq

def box5674_12_gram116 : Tree 12 := .close 1 0x9231
private theorem box5674_12_gram116_checked : box5674_12_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram116_run (by decide +kernel)

def box5674_12_gram114 : Tree 12 := .split 1 0xa397 3 9 (-114562471701376) box5674_12_gram115 box5674_12_gram116
private theorem box5674_12_gram114_checked : box5674_12_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram114_run box5674_12_gram114_left_eq box5674_12_gram114_right_eq box5674_12_gram115_checked box5674_12_gram116_checked

def box5674_12_gram112 : Tree 12 := .split 0 0x0 1 9 (51974598483952) box5674_12_gram113 box5674_12_gram114
private theorem box5674_12_gram112_checked : box5674_12_gram112.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram112_run box5674_12_gram112_left_eq box5674_12_gram112_right_eq box5674_12_gram113_checked box5674_12_gram114_checked

private def box5674_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram111_right.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b29372939063b932932153a7a397917371927590))).map Grid.toRows)
private def box5674_12_gram117_run0 : Option (Grid 12) := box5674_12_gram117_run0Rows.map Grid.ofRows
private theorem box5674_12_gram117_run0_eq : (box5674_12_gram111_right.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b29372939063b932932153a7a397917371927590)) = box5674_12_gram117_run0 := by decide +kernel

private def box5674_12_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run0.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b2937293))).map Grid.toRows)
private def box5674_12_gram117_run8 : Option (Grid 12) := box5674_12_gram117_run8Rows.map Grid.ofRows
private theorem box5674_12_gram117_run8_eq : (box5674_12_gram117_run0.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b2937293)) = box5674_12_gram117_run8 := by decide +kernel

private def box5674_12_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run8.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297))).map Grid.toRows)
private def box5674_12_gram117_run16 : Option (Grid 12) := box5674_12_gram117_run16Rows.map Grid.ofRows
private theorem box5674_12_gram117_run16_eq : (box5674_12_gram117_run8.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297)) = box5674_12_gram117_run16 := by decide +kernel

private def box5674_12_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run16.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297))).map Grid.toRows)
private def box5674_12_gram117_run24 : Option (Grid 12) := box5674_12_gram117_run24Rows.map Grid.ofRows
private theorem box5674_12_gram117_run24_eq : (box5674_12_gram117_run16.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297)) = box5674_12_gram117_run24 := by decide +kernel

private def box5674_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run24.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a2975097))).map Grid.toRows)
private def box5674_12_gram117_run32 : Option (Grid 12) := box5674_12_gram117_run32Rows.map Grid.ofRows
private theorem box5674_12_gram117_run32_eq : (box5674_12_gram117_run24.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a2975097)) = box5674_12_gram117_run32 := by decide +kernel

private def box5674_12_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run32.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5))).map Grid.toRows)
private def box5674_12_gram117_run40 : Option (Grid 12) := box5674_12_gram117_run40Rows.map Grid.ofRows
private theorem box5674_12_gram117_run40_eq : (box5674_12_gram117_run32.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5)) = box5674_12_gram117_run40 := by decide +kernel

private def box5674_12_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run40.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a295))).map Grid.toRows)
private def box5674_12_gram117_run48 : Option (Grid 12) := box5674_12_gram117_run48Rows.map Grid.ofRows
private theorem box5674_12_gram117_run48_eq : (box5674_12_gram117_run40.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a295)) = box5674_12_gram117_run48 := by decide +kernel

private def box5674_12_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run48.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b93293217590))).map Grid.toRows)
private def box5674_12_gram117_run56 : Option (Grid 12) := box5674_12_gram117_run56Rows.map Grid.ofRows
private theorem box5674_12_gram117_run56_eq : (box5674_12_gram117_run48.bind (run row5674Orientation.signs 8 0x9732932121303210329772a5a29595b3729391737192b93293217590)) = box5674_12_gram117_run56 := by decide +kernel

private def box5674_12_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram117_run56.bind (run row5674Orientation.signs 6 0x9732932121303210329772a5))).map Grid.toRows)
private def box5674_12_gram117_run64 : Option (Grid 12) := box5674_12_gram117_run64Rows.map Grid.ofRows
private theorem box5674_12_gram117_run64_eq : (box5674_12_gram117_run56.bind (run row5674Orientation.signs 6 0x9732932121303210329772a5)) = box5674_12_gram117_run64 := by decide +kernel

private theorem box5674_12_gram117_run : box5674_12_gram111_right.bind (run row5674Orientation.signs 70 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b29372939063b932932153a7a397917371927590) = box5674_12_gram117_run64 :=
  run_from_eq row5674Orientation.signs 8 62 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b29372939063b932932153a7a397917371927590 box5674_12_gram117_run0_eq (run_from_eq row5674Orientation.signs 8 54 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b2937293 box5674_12_gram117_run8_eq (run_from_eq row5674Orientation.signs 8 46 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297 box5674_12_gram117_run16_eq (run_from_eq row5674Orientation.signs 8 38 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297 box5674_12_gram117_run24_eq (run_from_eq row5674Orientation.signs 8 30 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a2975097 box5674_12_gram117_run32_eq (run_from_eq row5674Orientation.signs 8 22 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5 box5674_12_gram117_run40_eq (run_from_eq row5674Orientation.signs 8 14 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a295 box5674_12_gram117_run48_eq (run_from_eq row5674Orientation.signs 8 6 0x9732932121303210329772a5a29595b3729391737192b93293217590 box5674_12_gram117_run56_eq (box5674_12_gram117_run64_eq))))))))

def box5674_12_gram117 : Tree 12 := .close 70 0x9732932121303210329772a5a29595b3729391737192b932932175902130532053a7a2973297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a5a29595b390727590532053a7a297509772a595b3b932759053a7a397a297b39672a5a29595b3a2b3ba93b29372939063b932932153a7a397917371927590
private theorem box5674_12_gram117_checked : box5674_12_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram117_run (by decide +kernel)

def box5674_12_gram111 : Tree 12 := .split 9 0x72a595b6b3969063b9329321b29391329321 7 9 (-94839057151027) box5674_12_gram112 box5674_12_gram117
private theorem box5674_12_gram111_checked : box5674_12_gram111.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram111_run box5674_12_gram111_left_eq box5674_12_gram111_right_eq box5674_12_gram112_checked box5674_12_gram117_checked

private def box5674_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram110_right.bind (run row5674Orientation.signs 1 0xa194))).map Grid.toRows)
private def box5674_12_gram118_run0 : Option (Grid 12) := box5674_12_gram118_run0Rows.map Grid.ofRows
private theorem box5674_12_gram118_run0_eq : (box5674_12_gram110_right.bind (run row5674Orientation.signs 1 0xa194)) = box5674_12_gram118_run0 := by decide +kernel

private theorem box5674_12_gram118_run : box5674_12_gram110_right.bind (run row5674Orientation.signs 1 0xa194) = box5674_12_gram118_run0 :=
  box5674_12_gram118_run0_eq

private def box5674_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram118_run0 0 0 3 9 (-97758266283148) false).map Grid.toRows)
private def box5674_12_gram118_left : Option (Grid 12) := box5674_12_gram118_leftRows.map Grid.ofRows
private theorem box5674_12_gram118_left_eq : splitChild? row5674Orientation.signs box5674_12_gram118_run0 0 0 3 9 (-97758266283148) false = box5674_12_gram118_left := by decide +kernel

private def box5674_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram118_run0 0 0 3 9 (-97758266283148) true).map Grid.toRows)
private def box5674_12_gram118_right : Option (Grid 12) := box5674_12_gram118_rightRows.map Grid.ofRows
private theorem box5674_12_gram118_right_eq : splitChild? row5674Orientation.signs box5674_12_gram118_run0 0 0 3 9 (-97758266283148) true = box5674_12_gram118_right := by decide +kernel

private def box5674_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram118_left.bind (run row5674Orientation.signs 8 0x759095b6b396b162b062b9324091b2939063))).map Grid.toRows)
private def box5674_12_gram119_run0 : Option (Grid 12) := box5674_12_gram119_run0Rows.map Grid.ofRows
private theorem box5674_12_gram119_run0_eq : (box5674_12_gram118_left.bind (run row5674Orientation.signs 8 0x759095b6b396b162b062b9324091b2939063)) = box5674_12_gram119_run0 := by decide +kernel

private def box5674_12_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram119_run0.bind (run row5674Orientation.signs 1 0x7590))).map Grid.toRows)
private def box5674_12_gram119_run8 : Option (Grid 12) := box5674_12_gram119_run8Rows.map Grid.ofRows
private theorem box5674_12_gram119_run8_eq : (box5674_12_gram119_run0.bind (run row5674Orientation.signs 1 0x7590)) = box5674_12_gram119_run8 := by decide +kernel

private theorem box5674_12_gram119_run : box5674_12_gram118_left.bind (run row5674Orientation.signs 9 0x759095b6b396b162b062b9324091b2939063) = box5674_12_gram119_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x759095b6b396b162b062b9324091b2939063 box5674_12_gram119_run0_eq (box5674_12_gram119_run8_eq)

private def box5674_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram119_run8 0 0 7 9 (-94839057151027) false).map Grid.toRows)
private def box5674_12_gram119_left : Option (Grid 12) := box5674_12_gram119_leftRows.map Grid.ofRows
private theorem box5674_12_gram119_left_eq : splitChild? row5674Orientation.signs box5674_12_gram119_run8 0 0 7 9 (-94839057151027) false = box5674_12_gram119_left := by decide +kernel

private def box5674_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram119_run8 0 0 7 9 (-94839057151027) true).map Grid.toRows)
private def box5674_12_gram119_right : Option (Grid 12) := box5674_12_gram119_rightRows.map Grid.ofRows
private theorem box5674_12_gram119_right_eq : splitChild? row5674Orientation.signs box5674_12_gram119_run8 0 0 7 9 (-94839057151027) true = box5674_12_gram119_right := by decide +kernel

private def box5674_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram119_left.bind (run row5674Orientation.signs 7 0xa1b3b47053a7a397b79676937490))).map Grid.toRows)
private def box5674_12_gram120_run0 : Option (Grid 12) := box5674_12_gram120_run0Rows.map Grid.ofRows
private theorem box5674_12_gram120_run0_eq : (box5674_12_gram119_left.bind (run row5674Orientation.signs 7 0xa1b3b47053a7a397b79676937490)) = box5674_12_gram120_run0 := by decide +kernel

private theorem box5674_12_gram120_run : box5674_12_gram119_left.bind (run row5674Orientation.signs 7 0xa1b3b47053a7a397b79676937490) = box5674_12_gram120_run0 :=
  box5674_12_gram120_run0_eq

private def box5674_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram120_run0 0 0 1 9 (89479884840775) false).map Grid.toRows)
private def box5674_12_gram120_left : Option (Grid 12) := box5674_12_gram120_leftRows.map Grid.ofRows
private theorem box5674_12_gram120_left_eq : splitChild? row5674Orientation.signs box5674_12_gram120_run0 0 0 1 9 (89479884840775) false = box5674_12_gram120_left := by decide +kernel

private def box5674_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram120_run0 0 0 1 9 (89479884840775) true).map Grid.toRows)
private def box5674_12_gram120_right : Option (Grid 12) := box5674_12_gram120_rightRows.map Grid.ofRows
private theorem box5674_12_gram120_right_eq : splitChild? row5674Orientation.signs box5674_12_gram120_run0 0 0 1 9 (89479884840775) true = box5674_12_gram120_right := by decide +kernel

private theorem box5674_12_gram121_run : box5674_12_gram120_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram120_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram120_left

private def box5674_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram120_left 0 0 3 9 (-113649184326603) false).map Grid.toRows)
private def box5674_12_gram121_left : Option (Grid 12) := box5674_12_gram121_leftRows.map Grid.ofRows
private theorem box5674_12_gram121_left_eq : splitChild? row5674Orientation.signs box5674_12_gram120_left 0 0 3 9 (-113649184326603) false = box5674_12_gram121_left := by decide +kernel

private def box5674_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram120_left 0 0 3 9 (-113649184326603) true).map Grid.toRows)
private def box5674_12_gram121_right : Option (Grid 12) := box5674_12_gram121_rightRows.map Grid.ofRows
private theorem box5674_12_gram121_right_eq : splitChild? row5674Orientation.signs box5674_12_gram120_left 0 0 3 9 (-113649184326603) true = box5674_12_gram121_right := by decide +kernel

private def box5674_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram121_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396a29595b3a2b3ba93b29372939063b932))).map Grid.toRows)
private def box5674_12_gram122_run0 : Option (Grid 12) := box5674_12_gram122_run0Rows.map Grid.ofRows
private theorem box5674_12_gram122_run0_eq : (box5674_12_gram121_left.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396a29595b3a2b3ba93b29372939063b932)) = box5674_12_gram122_run0 := by decide +kernel

private def box5674_12_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram122_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396))).map Grid.toRows)
private def box5674_12_gram122_run8 : Option (Grid 12) := box5674_12_gram122_run8Rows.map Grid.ofRows
private theorem box5674_12_gram122_run8_eq : (box5674_12_gram122_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396)) = box5674_12_gram122_run8 := by decide +kernel

private def box5674_12_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram122_run8.bind (run row5674Orientation.signs 5 0x72a5a29595b3a2b3b2a3))).map Grid.toRows)
private def box5674_12_gram122_run16 : Option (Grid 12) := box5674_12_gram122_run16Rows.map Grid.ofRows
private theorem box5674_12_gram122_run16_eq : (box5674_12_gram122_run8.bind (run row5674Orientation.signs 5 0x72a5a29595b3a2b3b2a3)) = box5674_12_gram122_run16 := by decide +kernel

private theorem box5674_12_gram122_run : box5674_12_gram121_left.bind (run row5674Orientation.signs 21 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396a29595b3a2b3ba93b29372939063b932) = box5674_12_gram122_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396a29595b3a2b3ba93b29372939063b932 box5674_12_gram122_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396 box5674_12_gram122_run8_eq (box5674_12_gram122_run16_eq))

def box5674_12_gram122 : Tree 12 := .close 21 0x72a5a29595b3a2b3b2a3b3a2ba32b932759095ba53a7a397b396a29595b3a2b3ba93b29372939063b932
private theorem box5674_12_gram122_checked : box5674_12_gram122.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram122_run (by decide +kernel)

private def box5674_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram121_right.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2b162ba32b2612130a3973296a295b194a2b3ba93b2939263b932))).map Grid.toRows)
private def box5674_12_gram123_run0 : Option (Grid 12) := box5674_12_gram123_run0Rows.map Grid.ofRows
private theorem box5674_12_gram123_run0_eq : (box5674_12_gram121_right.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2b162ba32b2612130a3973296a295b194a2b3ba93b2939263b932)) = box5674_12_gram123_run0 := by decide +kernel

private def box5674_12_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram123_run0.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2b162ba32b2612130a397))).map Grid.toRows)
private def box5674_12_gram123_run8 : Option (Grid 12) := box5674_12_gram123_run8Rows.map Grid.ofRows
private theorem box5674_12_gram123_run8_eq : (box5674_12_gram123_run0.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2b162ba32b2612130a397)) = box5674_12_gram123_run8 := by decide +kernel

private theorem box5674_12_gram123_run : box5674_12_gram121_right.bind (run row5674Orientation.signs 16 0xa1b3a1b2b3a2b162ba32b2612130a3973296a295b194a2b3ba93b2939263b932) = box5674_12_gram123_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0xa1b3a1b2b3a2b162ba32b2612130a3973296a295b194a2b3ba93b2939263b932 box5674_12_gram123_run0_eq (box5674_12_gram123_run8_eq)

def box5674_12_gram123 : Tree 12 := .close 16 0xa1b3a1b2b3a2b162ba32b2612130a3973296a295b194a2b3ba93b2939263b932
private theorem box5674_12_gram123_checked : box5674_12_gram123.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram123_run (by decide +kernel)

def box5674_12_gram121 : Tree 12 := .split 0 0x0 3 9 (-113649184326603) box5674_12_gram122 box5674_12_gram123
private theorem box5674_12_gram121_checked : box5674_12_gram121.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram121_run box5674_12_gram121_left_eq box5674_12_gram121_right_eq box5674_12_gram122_checked box5674_12_gram123_checked

private def box5674_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram120_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b162b062b291b031b396b194b932439140919261))).map Grid.toRows)
private def box5674_12_gram124_run0 : Option (Grid 12) := box5674_12_gram124_run0Rows.map Grid.ofRows
private theorem box5674_12_gram124_run0_eq : (box5674_12_gram120_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b430b162b062b291b031b396b194b932439140919261)) = box5674_12_gram124_run0 := by decide +kernel

private def box5674_12_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram124_run0.bind (run row5674Orientation.signs 6 0x21b6b194b941b430b162b062))).map Grid.toRows)
private def box5674_12_gram124_run8 : Option (Grid 12) := box5674_12_gram124_run8Rows.map Grid.ofRows
private theorem box5674_12_gram124_run8_eq : (box5674_12_gram124_run0.bind (run row5674Orientation.signs 6 0x21b6b194b941b430b162b062)) = box5674_12_gram124_run8 := by decide +kernel

private theorem box5674_12_gram124_run : box5674_12_gram120_right.bind (run row5674Orientation.signs 14 0x21b6b194b941b430b162b062b291b031b396b194b932439140919261) = box5674_12_gram124_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x21b6b194b941b430b162b062b291b031b396b194b932439140919261 box5674_12_gram124_run0_eq (box5674_12_gram124_run8_eq)

def box5674_12_gram124 : Tree 12 := .close 14 0x21b6b194b941b430b162b062b291b031b396b194b932439140919261
private theorem box5674_12_gram124_checked : box5674_12_gram124.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram124_run (by decide +kernel)

def box5674_12_gram120 : Tree 12 := .split 7 0xa1b3b47053a7a397b79676937490 1 9 (89479884840775) box5674_12_gram121 box5674_12_gram124
private theorem box5674_12_gram120_checked : box5674_12_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram119_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram120_run box5674_12_gram120_left_eq box5674_12_gram120_right_eq box5674_12_gram121_checked box5674_12_gram124_checked

private def box5674_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram119_right.bind (run row5674Orientation.signs 1 0x7590))).map Grid.toRows)
private def box5674_12_gram125_run0 : Option (Grid 12) := box5674_12_gram125_run0Rows.map Grid.ofRows
private theorem box5674_12_gram125_run0_eq : (box5674_12_gram119_right.bind (run row5674Orientation.signs 1 0x7590)) = box5674_12_gram125_run0 := by decide +kernel

private theorem box5674_12_gram125_run : box5674_12_gram119_right.bind (run row5674Orientation.signs 1 0x7590) = box5674_12_gram125_run0 :=
  box5674_12_gram125_run0_eq

private def box5674_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram125_run0 0 0 1 9 (89479884840775) false).map Grid.toRows)
private def box5674_12_gram125_left : Option (Grid 12) := box5674_12_gram125_leftRows.map Grid.ofRows
private theorem box5674_12_gram125_left_eq : splitChild? row5674Orientation.signs box5674_12_gram125_run0 0 0 1 9 (89479884840775) false = box5674_12_gram125_left := by decide +kernel

private def box5674_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram125_run0 0 0 1 9 (89479884840775) true).map Grid.toRows)
private def box5674_12_gram125_right : Option (Grid 12) := box5674_12_gram125_rightRows.map Grid.ofRows
private theorem box5674_12_gram125_right_eq : splitChild? row5674Orientation.signs box5674_12_gram125_run0 0 0 1 9 (89479884840775) true = box5674_12_gram125_right := by decide +kernel

private theorem box5674_12_gram126_run : box5674_12_gram125_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram125_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram125_left

private def box5674_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram125_left 0 0 3 9 (-113649184326603) false).map Grid.toRows)
private def box5674_12_gram126_left : Option (Grid 12) := box5674_12_gram126_leftRows.map Grid.ofRows
private theorem box5674_12_gram126_left_eq : splitChild? row5674Orientation.signs box5674_12_gram125_left 0 0 3 9 (-113649184326603) false = box5674_12_gram126_left := by decide +kernel

private def box5674_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram125_left 0 0 3 9 (-113649184326603) true).map Grid.toRows)
private def box5674_12_gram126_right : Option (Grid 12) := box5674_12_gram126_rightRows.map Grid.ofRows
private theorem box5674_12_gram126_right_eq : splitChild? row5674Orientation.signs box5674_12_gram125_left 0 0 3 9 (-113649184326603) true = box5674_12_gram126_right := by decide +kernel

private def box5674_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram126_left.bind (run row5674Orientation.signs 8 0x973292612130329772a5a29595b3a2b3ba93b9327590532053a7a3975097b396b29372939063b932))).map Grid.toRows)
private def box5674_12_gram127_run0 : Option (Grid 12) := box5674_12_gram127_run0Rows.map Grid.ofRows
private theorem box5674_12_gram127_run0_eq : (box5674_12_gram126_left.bind (run row5674Orientation.signs 8 0x973292612130329772a5a29595b3a2b3ba93b9327590532053a7a3975097b396b29372939063b932)) = box5674_12_gram127_run0 := by decide +kernel

private def box5674_12_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram127_run0.bind (run row5674Orientation.signs 8 0x973292612130329772a5a29595b3a2b3ba93b93275905320))).map Grid.toRows)
private def box5674_12_gram127_run8 : Option (Grid 12) := box5674_12_gram127_run8Rows.map Grid.ofRows
private theorem box5674_12_gram127_run8_eq : (box5674_12_gram127_run0.bind (run row5674Orientation.signs 8 0x973292612130329772a5a29595b3a2b3ba93b93275905320)) = box5674_12_gram127_run8 := by decide +kernel

private def box5674_12_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram127_run8.bind (run row5674Orientation.signs 4 0x9732926121303297))).map Grid.toRows)
private def box5674_12_gram127_run16 : Option (Grid 12) := box5674_12_gram127_run16Rows.map Grid.ofRows
private theorem box5674_12_gram127_run16_eq : (box5674_12_gram127_run8.bind (run row5674Orientation.signs 4 0x9732926121303297)) = box5674_12_gram127_run16 := by decide +kernel

private theorem box5674_12_gram127_run : box5674_12_gram126_left.bind (run row5674Orientation.signs 20 0x973292612130329772a5a29595b3a2b3ba93b9327590532053a7a3975097b396b29372939063b932) = box5674_12_gram127_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x973292612130329772a5a29595b3a2b3ba93b9327590532053a7a3975097b396b29372939063b932 box5674_12_gram127_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x973292612130329772a5a29595b3a2b3ba93b93275905320 box5674_12_gram127_run8_eq (box5674_12_gram127_run16_eq))

def box5674_12_gram127 : Tree 12 := .close 20 0x973292612130329772a5a29595b3a2b3ba93b9327590532053a7a3975097b396b29372939063b932
private theorem box5674_12_gram127_checked : box5674_12_gram127.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram127_run (by decide +kernel)

private def box5674_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram126_right.bind (run row5674Orientation.signs 8 0x72a5a2b37293759095baa397b3963296a295ba9392639063b932))).map Grid.toRows)
private def box5674_12_gram128_run0 : Option (Grid 12) := box5674_12_gram128_run0Rows.map Grid.ofRows
private theorem box5674_12_gram128_run0_eq : (box5674_12_gram126_right.bind (run row5674Orientation.signs 8 0x72a5a2b37293759095baa397b3963296a295ba9392639063b932)) = box5674_12_gram128_run0 := by decide +kernel

private def box5674_12_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram128_run0.bind (run row5674Orientation.signs 5 0x72a5a2b37293759095ba))).map Grid.toRows)
private def box5674_12_gram128_run8 : Option (Grid 12) := box5674_12_gram128_run8Rows.map Grid.ofRows
private theorem box5674_12_gram128_run8_eq : (box5674_12_gram128_run0.bind (run row5674Orientation.signs 5 0x72a5a2b37293759095ba)) = box5674_12_gram128_run8 := by decide +kernel

private theorem box5674_12_gram128_run : box5674_12_gram126_right.bind (run row5674Orientation.signs 13 0x72a5a2b37293759095baa397b3963296a295ba9392639063b932) = box5674_12_gram128_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5a2b37293759095baa397b3963296a295ba9392639063b932 box5674_12_gram128_run0_eq (box5674_12_gram128_run8_eq)

def box5674_12_gram128 : Tree 12 := .close 13 0x72a5a2b37293759095baa397b3963296a295ba9392639063b932
private theorem box5674_12_gram128_checked : box5674_12_gram128.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram126_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram128_run (by decide +kernel)

def box5674_12_gram126 : Tree 12 := .split 0 0x0 3 9 (-113649184326603) box5674_12_gram127 box5674_12_gram128
private theorem box5674_12_gram126_checked : box5674_12_gram126.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram126_run box5674_12_gram126_left_eq box5674_12_gram126_right_eq box5674_12_gram127_checked box5674_12_gram128_checked

private def box5674_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram125_right.bind (run row5674Orientation.signs 8 0xb194b491b941b430b162b291b0314021b396b194b9324291b4304210439140919261))).map Grid.toRows)
private def box5674_12_gram129_run0 : Option (Grid 12) := box5674_12_gram129_run0Rows.map Grid.ofRows
private theorem box5674_12_gram129_run0_eq : (box5674_12_gram125_right.bind (run row5674Orientation.signs 8 0xb194b491b941b430b162b291b0314021b396b194b9324291b4304210439140919261)) = box5674_12_gram129_run0 := by decide +kernel

private def box5674_12_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram129_run0.bind (run row5674Orientation.signs 8 0xb194b491b941b430b162b291b0314021b396))).map Grid.toRows)
private def box5674_12_gram129_run8 : Option (Grid 12) := box5674_12_gram129_run8Rows.map Grid.ofRows
private theorem box5674_12_gram129_run8_eq : (box5674_12_gram129_run0.bind (run row5674Orientation.signs 8 0xb194b491b941b430b162b291b0314021b396)) = box5674_12_gram129_run8 := by decide +kernel

private def box5674_12_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram129_run8.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_12_gram129_run16 : Option (Grid 12) := box5674_12_gram129_run16Rows.map Grid.ofRows
private theorem box5674_12_gram129_run16_eq : (box5674_12_gram129_run8.bind (run row5674Orientation.signs 1 0xb194)) = box5674_12_gram129_run16 := by decide +kernel

private theorem box5674_12_gram129_run : box5674_12_gram125_right.bind (run row5674Orientation.signs 17 0xb194b491b941b430b162b291b0314021b396b194b9324291b4304210439140919261) = box5674_12_gram129_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb194b491b941b430b162b291b0314021b396b194b9324291b4304210439140919261 box5674_12_gram129_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb194b491b941b430b162b291b0314021b396 box5674_12_gram129_run8_eq (box5674_12_gram129_run16_eq))

def box5674_12_gram129 : Tree 12 := .close 17 0xb194b491b941b430b162b291b0314021b396b194b9324291b4304210439140919261
private theorem box5674_12_gram129_checked : box5674_12_gram129.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram125_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram129_run (by decide +kernel)

def box5674_12_gram125 : Tree 12 := .split 1 0x7590 1 9 (89479884840775) box5674_12_gram126 box5674_12_gram129
private theorem box5674_12_gram125_checked : box5674_12_gram125.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram119_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram125_run box5674_12_gram125_left_eq box5674_12_gram125_right_eq box5674_12_gram126_checked box5674_12_gram129_checked

def box5674_12_gram119 : Tree 12 := .split 9 0x759095b6b396b162b062b9324091b2939063 7 9 (-94839057151027) box5674_12_gram120 box5674_12_gram125
private theorem box5674_12_gram119_checked : box5674_12_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram119_run box5674_12_gram119_left_eq box5674_12_gram119_right_eq box5674_12_gram120_checked box5674_12_gram125_checked

private def box5674_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram118_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b2b9329321213095baa39753963296ba93b2939263b932))).map Grid.toRows)
private def box5674_12_gram130_run0 : Option (Grid 12) := box5674_12_gram130_run0Rows.map Grid.ofRows
private theorem box5674_12_gram130_run0_eq : (box5674_12_gram118_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b2b9329321213095baa39753963296ba93b2939263b932)) = box5674_12_gram130_run0 := by decide +kernel

private def box5674_12_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram130_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b2b93293212130))).map Grid.toRows)
private def box5674_12_gram130_run8 : Option (Grid 12) := box5674_12_gram130_run8Rows.map Grid.ofRows
private theorem box5674_12_gram130_run8_eq : (box5674_12_gram130_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b37593b2937293926353b2b93293212130)) = box5674_12_gram130_run8 := by decide +kernel

private def box5674_12_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram130_run8.bind (run row5674Orientation.signs 4 0x72a5a29595b3a2b3))).map Grid.toRows)
private def box5674_12_gram130_run16 : Option (Grid 12) := box5674_12_gram130_run16Rows.map Grid.ofRows
private theorem box5674_12_gram130_run16_eq : (box5674_12_gram130_run8.bind (run row5674Orientation.signs 4 0x72a5a29595b3a2b3)) = box5674_12_gram130_run16 := by decide +kernel

private theorem box5674_12_gram130_run : box5674_12_gram118_right.bind (run row5674Orientation.signs 20 0x72a5a29595b3a2b37593b2937293926353b2b9329321213095baa39753963296ba93b2939263b932) = box5674_12_gram130_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x72a5a29595b3a2b37593b2937293926353b2b9329321213095baa39753963296ba93b2939263b932 box5674_12_gram130_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a29595b3a2b37593b2937293926353b2b93293212130 box5674_12_gram130_run8_eq (box5674_12_gram130_run16_eq))

def box5674_12_gram130 : Tree 12 := .close 20 0x72a5a29595b3a2b37593b2937293926353b2b9329321213095baa39753963296ba93b2939263b932
private theorem box5674_12_gram130_checked : box5674_12_gram130.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram130_run (by decide +kernel)

def box5674_12_gram118 : Tree 12 := .split 1 0xa194 3 9 (-97758266283148) box5674_12_gram119 box5674_12_gram130
private theorem box5674_12_gram118_checked : box5674_12_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram118_run box5674_12_gram118_left_eq box5674_12_gram118_right_eq box5674_12_gram119_checked box5674_12_gram130_checked

def box5674_12_gram110 : Tree 12 := .split 1 0xa397 1 9 (70413143799421) box5674_12_gram111 box5674_12_gram118
private theorem box5674_12_gram110_checked : box5674_12_gram110.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram110_run box5674_12_gram110_left_eq box5674_12_gram110_right_eq box5674_12_gram111_checked box5674_12_gram118_checked

private theorem box5674_12_gram131_run : box5674_12_gram109_right.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram109_right :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram109_right

private def box5674_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram109_right 0 0 1 9 (70413143799421) false).map Grid.toRows)
private def box5674_12_gram131_left : Option (Grid 12) := box5674_12_gram131_leftRows.map Grid.ofRows
private theorem box5674_12_gram131_left_eq : splitChild? row5674Orientation.signs box5674_12_gram109_right 0 0 1 9 (70413143799421) false = box5674_12_gram131_left := by decide +kernel

private def box5674_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram109_right 0 0 1 9 (70413143799421) true).map Grid.toRows)
private def box5674_12_gram131_right : Option (Grid 12) := box5674_12_gram131_rightRows.map Grid.ofRows
private theorem box5674_12_gram131_right_eq : splitChild? row5674Orientation.signs box5674_12_gram109_right 0 0 1 9 (70413143799421) true = box5674_12_gram131_right := by decide +kernel

private def box5674_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram131_left.bind (run row5674Orientation.signs 4 0x7693b293b9329321))).map Grid.toRows)
private def box5674_12_gram132_run0 : Option (Grid 12) := box5674_12_gram132_run0Rows.map Grid.ofRows
private theorem box5674_12_gram132_run0_eq : (box5674_12_gram131_left.bind (run row5674Orientation.signs 4 0x7693b293b9329321)) = box5674_12_gram132_run0 := by decide +kernel

private theorem box5674_12_gram132_run : box5674_12_gram131_left.bind (run row5674Orientation.signs 4 0x7693b293b9329321) = box5674_12_gram132_run0 :=
  box5674_12_gram132_run0_eq

private def box5674_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram132_run0 0 0 7 9 (-49338460039981) false).map Grid.toRows)
private def box5674_12_gram132_left : Option (Grid 12) := box5674_12_gram132_leftRows.map Grid.ofRows
private theorem box5674_12_gram132_left_eq : splitChild? row5674Orientation.signs box5674_12_gram132_run0 0 0 7 9 (-49338460039981) false = box5674_12_gram132_left := by decide +kernel

private def box5674_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram132_run0 0 0 7 9 (-49338460039981) true).map Grid.toRows)
private def box5674_12_gram132_right : Option (Grid 12) := box5674_12_gram132_rightRows.map Grid.ofRows
private theorem box5674_12_gram132_right_eq : splitChild? row5674Orientation.signs box5674_12_gram132_run0 0 0 7 9 (-49338460039981) true = box5674_12_gram132_right := by decide +kernel

private def box5674_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram132_left.bind (run row5674Orientation.signs 8 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b67693a173917390637192b932a39772a5))).map Grid.toRows)
private def box5674_12_gram133_run0 : Option (Grid 12) := box5674_12_gram133_run0Rows.map Grid.ofRows
private theorem box5674_12_gram133_run0_eq : (box5674_12_gram132_left.bind (run row5674Orientation.signs 8 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b67693a173917390637192b932a39772a5)) = box5674_12_gram133_run0 := by decide +kernel

private def box5674_12_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram133_run0.bind (run row5674Orientation.signs 8 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b6))).map Grid.toRows)
private def box5674_12_gram133_run8 : Option (Grid 12) := box5674_12_gram133_run8Rows.map Grid.ofRows
private theorem box5674_12_gram133_run8_eq : (box5674_12_gram133_run0.bind (run row5674Orientation.signs 8 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b6)) = box5674_12_gram133_run8 := by decide +kernel

private def box5674_12_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram133_run8.bind (run row5674Orientation.signs 8 0x65a753a75097b39672a5a29175909173906371925062))).map Grid.toRows)
private def box5674_12_gram133_run16 : Option (Grid 12) := box5674_12_gram133_run16Rows.map Grid.ofRows
private theorem box5674_12_gram133_run16_eq : (box5674_12_gram133_run8.bind (run row5674Orientation.signs 8 0x65a753a75097b39672a5a29175909173906371925062)) = box5674_12_gram133_run16 := by decide +kernel

private def box5674_12_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram133_run16.bind (run row5674Orientation.signs 3 0x65a753a75097))).map Grid.toRows)
private def box5674_12_gram133_run24 : Option (Grid 12) := box5674_12_gram133_run24Rows.map Grid.ofRows
private theorem box5674_12_gram133_run24_eq : (box5674_12_gram133_run16.bind (run row5674Orientation.signs 3 0x65a753a75097)) = box5674_12_gram133_run24 := by decide +kernel

private theorem box5674_12_gram133_run : box5674_12_gram132_left.bind (run row5674Orientation.signs 27 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b67693a173917390637192b932a39772a5) = box5674_12_gram133_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b67693a173917390637192b932a39772a5 box5674_12_gram133_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b6 box5674_12_gram133_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x65a753a75097b39672a5a29175909173906371925062 box5674_12_gram133_run16_eq (box5674_12_gram133_run24_eq)))

private def box5674_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram133_run24 0 0 3 9 (-114520308233037) false).map Grid.toRows)
private def box5674_12_gram133_left : Option (Grid 12) := box5674_12_gram133_leftRows.map Grid.ofRows
private theorem box5674_12_gram133_left_eq : splitChild? row5674Orientation.signs box5674_12_gram133_run24 0 0 3 9 (-114520308233037) false = box5674_12_gram133_left := by decide +kernel

private def box5674_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram133_run24 0 0 3 9 (-114520308233037) true).map Grid.toRows)
private def box5674_12_gram133_right : Option (Grid 12) := box5674_12_gram133_rightRows.map Grid.ofRows
private theorem box5674_12_gram133_right_eq : splitChild? row5674Orientation.signs box5674_12_gram133_run24 0 0 3 9 (-114520308233037) true = box5674_12_gram133_right := by decide +kernel

private def box5674_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram133_left.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293729391739073906371925062b9325320))).map Grid.toRows)
private def box5674_12_gram134_run0 : Option (Grid 12) := box5674_12_gram134_run0Rows.map Grid.ofRows
private theorem box5674_12_gram134_run0_eq : (box5674_12_gram133_left.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293729391739073906371925062b9325320)) = box5674_12_gram134_run0 := by decide +kernel

private def box5674_12_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run0.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293))).map Grid.toRows)
private def box5674_12_gram134_run8 : Option (Grid 12) := box5674_12_gram134_run8Rows.map Grid.ofRows
private theorem box5674_12_gram134_run8_eq : (box5674_12_gram134_run0.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293)) = box5674_12_gram134_run8 := by decide +kernel

private def box5674_12_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run8.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a397))).map Grid.toRows)
private def box5674_12_gram134_run16 : Option (Grid 12) := box5674_12_gram134_run16Rows.map Grid.ofRows
private theorem box5674_12_gram134_run16_eq : (box5674_12_gram134_run8.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a397)) = box5674_12_gram134_run16 := by decide +kernel

private def box5674_12_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run16.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932))).map Grid.toRows)
private def box5674_12_gram134_run24 : Option (Grid 12) := box5674_12_gram134_run24Rows.map Grid.ofRows
private theorem box5674_12_gram134_run24_eq : (box5674_12_gram134_run16.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932)) = box5674_12_gram134_run24 := by decide +kernel

private def box5674_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run24.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a173))).map Grid.toRows)
private def box5674_12_gram134_run32 : Option (Grid 12) := box5674_12_gram134_run32Rows.map Grid.ofRows
private theorem box5674_12_gram134_run32_eq : (box5674_12_gram134_run24.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a173)) = box5674_12_gram134_run32 := by decide +kernel

private def box5674_12_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run32.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a7))).map Grid.toRows)
private def box5674_12_gram134_run40 : Option (Grid 12) := box5674_12_gram134_run40Rows.map Grid.ofRows
private theorem box5674_12_gram134_run40_eq : (box5674_12_gram134_run32.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a7)) = box5674_12_gram134_run40 := by decide +kernel

private def box5674_12_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run40.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b052))).map Grid.toRows)
private def box5674_12_gram134_run48 : Option (Grid 12) := box5674_12_gram134_run48Rows.map Grid.ofRows
private theorem box5674_12_gram134_run48_eq : (box5674_12_gram134_run40.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b052)) = box5674_12_gram134_run48 := by decide +kernel

private def box5674_12_gram134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run48.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a2975097))).map Grid.toRows)
private def box5674_12_gram134_run56 : Option (Grid 12) := box5674_12_gram134_run56Rows.map Grid.ofRows
private theorem box5674_12_gram134_run56_eq : (box5674_12_gram134_run48.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a2975097)) = box5674_12_gram134_run56 := by decide +kernel

private def box5674_12_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run56.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b052429140916521))).map Grid.toRows)
private def box5674_12_gram134_run64 : Option (Grid 12) := box5674_12_gram134_run64Rows.map Grid.ofRows
private theorem box5674_12_gram134_run64_eq : (box5674_12_gram134_run56.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b052429140916521)) = box5674_12_gram134_run64 := by decide +kernel

private def box5674_12_gram134_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run64.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b37093))).map Grid.toRows)
private def box5674_12_gram134_run72 : Option (Grid 12) := box5674_12_gram134_run72Rows.map Grid.ofRows
private theorem box5674_12_gram134_run72_eq : (box5674_12_gram134_run64.bind (run row5674Orientation.signs 8 0x927442b374924291b4304310421074b8409772a5a295b265907495b37093)) = box5674_12_gram134_run72 := by decide +kernel

private def box5674_12_gram134_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram134_run72.bind (run row5674Orientation.signs 7 0x927442b374924291b43043104210))).map Grid.toRows)
private def box5674_12_gram134_run80 : Option (Grid 12) := box5674_12_gram134_run80Rows.map Grid.ofRows
private theorem box5674_12_gram134_run80_eq : (box5674_12_gram134_run72.bind (run row5674Orientation.signs 7 0x927442b374924291b43043104210)) = box5674_12_gram134_run80 := by decide +kernel

private theorem box5674_12_gram134_run : box5674_12_gram133_left.bind (run row5674Orientation.signs 87 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293729391739073906371925062b9325320) = box5674_12_gram134_run80 :=
  run_from_eq row5674Orientation.signs 8 79 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293729391739073906371925062b9325320 box5674_12_gram134_run0_eq (run_from_eq row5674Orientation.signs 8 71 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293 box5674_12_gram134_run8_eq (run_from_eq row5674Orientation.signs 8 63 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a397 box5674_12_gram134_run16_eq (run_from_eq row5674Orientation.signs 8 55 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932 box5674_12_gram134_run24_eq (run_from_eq row5674Orientation.signs 8 47 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a173 box5674_12_gram134_run32_eq (run_from_eq row5674Orientation.signs 8 39 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a7 box5674_12_gram134_run40_eq (run_from_eq row5674Orientation.signs 8 31 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b052 box5674_12_gram134_run48_eq (run_from_eq row5674Orientation.signs 8 23 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a2975097 box5674_12_gram134_run56_eq (run_from_eq row5674Orientation.signs 8 15 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b052429140916521 box5674_12_gram134_run64_eq (run_from_eq row5674Orientation.signs 8 7 0x927442b374924291b4304310421074b8409772a5a295b265907495b37093 box5674_12_gram134_run72_eq (box5674_12_gram134_run80_eq))))))))))

def box5674_12_gram134 : Tree 12 := .close 87 0x927442b374924291b4304310421074b8409772a5a295b265907495b370939173749271929072b0524291409165214270b4304230512074b853a7a297509772a5a29595b351b3917371925062b0524391a291409175904290b430532065a753a75097b39672a595b3a2b3ba93a1739173b07353b27192b162b0625062b932439140917590532065a753a7a697a3975097b796b39672a595b37693b293a293729391739073906371925062b9325320
private theorem box5674_12_gram134_checked : box5674_12_gram134.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram134_run (by decide +kernel)

private def box5674_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram133_right.bind (run row5674Orientation.signs 1 0x9231))).map Grid.toRows)
private def box5674_12_gram135_run0 : Option (Grid 12) := box5674_12_gram135_run0Rows.map Grid.ofRows
private theorem box5674_12_gram135_run0_eq : (box5674_12_gram133_right.bind (run row5674Orientation.signs 1 0x9231)) = box5674_12_gram135_run0 := by decide +kernel

private theorem box5674_12_gram135_run : box5674_12_gram133_right.bind (run row5674Orientation.signs 1 0x9231) = box5674_12_gram135_run0 :=
  box5674_12_gram135_run0_eq

def box5674_12_gram135 : Tree 12 := .close 1 0x9231
private theorem box5674_12_gram135_checked : box5674_12_gram135.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram135_run (by decide +kernel)

def box5674_12_gram133 : Tree 12 := .split 27 0x65a753a75097b39672a5a2917590917390637192506265a772a5a295a29193217590a69795b67693a173917390637192b932a39772a5 3 9 (-114520308233037) box5674_12_gram134 box5674_12_gram135
private theorem box5674_12_gram133_checked : box5674_12_gram133.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram133_run box5674_12_gram133_left_eq box5674_12_gram133_right_eq box5674_12_gram134_checked box5674_12_gram135_checked

private def box5674_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram132_right.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062b93265a7a6976197b796719690767691))).map Grid.toRows)
private def box5674_12_gram136_run0 : Option (Grid 12) := box5674_12_gram136_run0Rows.map Grid.ofRows
private theorem box5674_12_gram136_run0_eq : (box5674_12_gram132_right.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062b93265a7a6976197b796719690767691)) = box5674_12_gram136_run0 := by decide +kernel

private def box5674_12_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram136_run0.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062))).map Grid.toRows)
private def box5674_12_gram136_run8 : Option (Grid 12) := box5674_12_gram136_run8Rows.map Grid.ofRows
private theorem box5674_12_gram136_run8_eq : (box5674_12_gram136_run0.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062)) = box5674_12_gram136_run8 := by decide +kernel

private def box5674_12_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram136_run8.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031))).map Grid.toRows)
private def box5674_12_gram136_run16 : Option (Grid 12) := box5674_12_gram136_run16Rows.map Grid.ofRows
private theorem box5674_12_gram136_run16_eq : (box5674_12_gram136_run8.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031)) = box5674_12_gram136_run16 := by decide +kernel

private def box5674_12_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram136_run16.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b430))).map Grid.toRows)
private def box5674_12_gram136_run24 : Option (Grid 12) := box5674_12_gram136_run24Rows.map Grid.ofRows
private theorem box5674_12_gram136_run24_eq : (box5674_12_gram136_run16.bind (run row5674Orientation.signs 8 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b430)) = box5674_12_gram136_run24 := by decide +kernel

private def box5674_12_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram136_run24.bind (run row5674Orientation.signs 8 0x9042429140914261904164304230431042106497))).map Grid.toRows)
private def box5674_12_gram136_run32 : Option (Grid 12) := box5674_12_gram136_run32Rows.map Grid.ofRows
private theorem box5674_12_gram136_run32_eq : (box5674_12_gram136_run24.bind (run row5674Orientation.signs 8 0x9042429140914261904164304230431042106497)) = box5674_12_gram136_run32 := by decide +kernel

private def box5674_12_gram136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram136_run32.bind (run row5674Orientation.signs 2 0x90424291))).map Grid.toRows)
private def box5674_12_gram136_run40 : Option (Grid 12) := box5674_12_gram136_run40Rows.map Grid.ofRows
private theorem box5674_12_gram136_run40_eq : (box5674_12_gram136_run32.bind (run row5674Orientation.signs 2 0x90424291)) = box5674_12_gram136_run40 := by decide +kernel

private theorem box5674_12_gram136_run : box5674_12_gram132_right.bind (run row5674Orientation.signs 42 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062b93265a7a6976197b796719690767691) = box5674_12_gram136_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062b93265a7a6976197b796719690767691 box5674_12_gram136_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062 box5674_12_gram136_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031 box5674_12_gram136_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b430 box5674_12_gram136_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x9042429140914261904164304230431042106497 box5674_12_gram136_run32_eq (box5674_12_gram136_run40_eq)))))

def box5674_12_gram136 : Tree 12 := .close 42 0x904242914091426190416430423043104210649760974097907474b8b47074b8b052b4305097b396b06264914391409174317031759095baba9671969173b07390735062b93265a7a6976197b796719690767691
private theorem box5674_12_gram136_checked : box5674_12_gram136.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram136_run (by decide +kernel)

def box5674_12_gram132 : Tree 12 := .split 4 0x7693b293b9329321 7 9 (-49338460039981) box5674_12_gram133 box5674_12_gram136
private theorem box5674_12_gram132_checked : box5674_12_gram132.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram131_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram132_run box5674_12_gram132_left_eq box5674_12_gram132_right_eq box5674_12_gram133_checked box5674_12_gram136_checked

private theorem box5674_12_gram137_run : box5674_12_gram131_right.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram131_right :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram131_right

private def box5674_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram131_right 0 0 3 9 (-97758266283148) false).map Grid.toRows)
private def box5674_12_gram137_left : Option (Grid 12) := box5674_12_gram137_leftRows.map Grid.ofRows
private theorem box5674_12_gram137_left_eq : splitChild? row5674Orientation.signs box5674_12_gram131_right 0 0 3 9 (-97758266283148) false = box5674_12_gram137_left := by decide +kernel

private def box5674_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram131_right 0 0 3 9 (-97758266283148) true).map Grid.toRows)
private def box5674_12_gram137_right : Option (Grid 12) := box5674_12_gram137_rightRows.map Grid.ofRows
private theorem box5674_12_gram137_right_eq : splitChild? row5674Orientation.signs box5674_12_gram131_right 0 0 3 9 (-97758266283148) true = box5674_12_gram137_right := by decide +kernel

private def box5674_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram137_left.bind (run row5674Orientation.signs 8 0x95b6b396b162b062b932b29390634391))).map Grid.toRows)
private def box5674_12_gram138_run0 : Option (Grid 12) := box5674_12_gram138_run0Rows.map Grid.ofRows
private theorem box5674_12_gram138_run0_eq : (box5674_12_gram137_left.bind (run row5674Orientation.signs 8 0x95b6b396b162b062b932b29390634391)) = box5674_12_gram138_run0 := by decide +kernel

private theorem box5674_12_gram138_run : box5674_12_gram137_left.bind (run row5674Orientation.signs 8 0x95b6b396b162b062b932b29390634391) = box5674_12_gram138_run0 :=
  box5674_12_gram138_run0_eq

private def box5674_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram138_run0 0 0 7 9 (-49338460039981) false).map Grid.toRows)
private def box5674_12_gram138_left : Option (Grid 12) := box5674_12_gram138_leftRows.map Grid.ofRows
private theorem box5674_12_gram138_left_eq : splitChild? row5674Orientation.signs box5674_12_gram138_run0 0 0 7 9 (-49338460039981) false = box5674_12_gram138_left := by decide +kernel

private def box5674_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram138_run0 0 0 7 9 (-49338460039981) true).map Grid.toRows)
private def box5674_12_gram138_right : Option (Grid 12) := box5674_12_gram138_rightRows.map Grid.ofRows
private theorem box5674_12_gram138_right_eq : splitChild? row5674Orientation.signs box5674_12_gram138_run0 0 0 7 9 (-49338460039981) true = box5674_12_gram138_right := by decide +kernel

private def box5674_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram138_left.bind (run row5674Orientation.signs 4 0xa697a397b7967693))).map Grid.toRows)
private def box5674_12_gram139_run0 : Option (Grid 12) := box5674_12_gram139_run0Rows.map Grid.ofRows
private theorem box5674_12_gram139_run0_eq : (box5674_12_gram138_left.bind (run row5674Orientation.signs 4 0xa697a397b7967693)) = box5674_12_gram139_run0 := by decide +kernel

private theorem box5674_12_gram139_run : box5674_12_gram138_left.bind (run row5674Orientation.signs 4 0xa697a397b7967693) = box5674_12_gram139_run0 :=
  box5674_12_gram139_run0_eq

private def box5674_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram139_run0 0 0 1 9 (89479884840775) false).map Grid.toRows)
private def box5674_12_gram139_left : Option (Grid 12) := box5674_12_gram139_leftRows.map Grid.ofRows
private theorem box5674_12_gram139_left_eq : splitChild? row5674Orientation.signs box5674_12_gram139_run0 0 0 1 9 (89479884840775) false = box5674_12_gram139_left := by decide +kernel

private def box5674_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram139_run0 0 0 1 9 (89479884840775) true).map Grid.toRows)
private def box5674_12_gram139_right : Option (Grid 12) := box5674_12_gram139_rightRows.map Grid.ofRows
private theorem box5674_12_gram139_right_eq : splitChild? row5674Orientation.signs box5674_12_gram139_run0 0 0 1 9 (89479884840775) true = box5674_12_gram139_right := by decide +kernel

private def box5674_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram139_left.bind (run row5674Orientation.signs 8 0x759050627490b091402174b8b496b19464924291b4304230421065a743914091))).map Grid.toRows)
private def box5674_12_gram140_run0 : Option (Grid 12) := box5674_12_gram140_run0Rows.map Grid.ofRows
private theorem box5674_12_gram140_run0_eq : (box5674_12_gram139_left.bind (run row5674Orientation.signs 8 0x759050627490b091402174b8b496b19464924291b4304230421065a743914091)) = box5674_12_gram140_run0 := by decide +kernel

private def box5674_12_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram140_run0.bind (run row5674Orientation.signs 8 0x759050627490b091402174b8b496b194))).map Grid.toRows)
private def box5674_12_gram140_run8 : Option (Grid 12) := box5674_12_gram140_run8Rows.map Grid.ofRows
private theorem box5674_12_gram140_run8_eq : (box5674_12_gram140_run0.bind (run row5674Orientation.signs 8 0x759050627490b091402174b8b496b194)) = box5674_12_gram140_run8 := by decide +kernel

private theorem box5674_12_gram140_run : box5674_12_gram139_left.bind (run row5674Orientation.signs 16 0x759050627490b091402174b8b496b19464924291b4304230421065a743914091) = box5674_12_gram140_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x759050627490b091402174b8b496b19464924291b4304230421065a743914091 box5674_12_gram140_run0_eq (box5674_12_gram140_run8_eq)

private def box5674_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram140_run8 0 0 3 9 (-113649184326603) false).map Grid.toRows)
private def box5674_12_gram140_left : Option (Grid 12) := box5674_12_gram140_leftRows.map Grid.ofRows
private theorem box5674_12_gram140_left_eq : splitChild? row5674Orientation.signs box5674_12_gram140_run8 0 0 3 9 (-113649184326603) false = box5674_12_gram140_left := by decide +kernel

private def box5674_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram140_run8 0 0 3 9 (-113649184326603) true).map Grid.toRows)
private def box5674_12_gram140_right : Option (Grid 12) := box5674_12_gram140_rightRows.map Grid.ofRows
private theorem box5674_12_gram140_right_eq : splitChild? row5674Orientation.signs box5674_12_gram140_run8 0 0 3 9 (-113649184326603) true = box5674_12_gram140_right := by decide +kernel

private def box5674_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram140_left.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b3967693b293729390739063b932b4324391))).map Grid.toRows)
private def box5674_12_gram141_run0 : Option (Grid 12) := box5674_12_gram141_run0Rows.map Grid.ofRows
private theorem box5674_12_gram141_run0_eq : (box5674_12_gram140_left.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b3967693b293729390739063b932b4324391)) = box5674_12_gram141_run0 := by decide +kernel

private def box5674_12_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram141_run0.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b396))).map Grid.toRows)
private def box5674_12_gram141_run8 : Option (Grid 12) := box5674_12_gram141_run8Rows.map Grid.ofRows
private theorem box5674_12_gram141_run8_eq : (box5674_12_gram141_run0.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b396)) = box5674_12_gram141_run8 := by decide +kernel

private def box5674_12_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram141_run8.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320))).map Grid.toRows)
private def box5674_12_gram141_run16 : Option (Grid 12) := box5674_12_gram141_run16Rows.map Grid.ofRows
private theorem box5674_12_gram141_run16_eq : (box5674_12_gram141_run8.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320)) = box5674_12_gram141_run16 := by decide +kernel

private def box5674_12_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram141_run16.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93))).map Grid.toRows)
private def box5674_12_gram141_run24 : Option (Grid 12) := box5674_12_gram141_run24Rows.map Grid.ofRows
private theorem box5674_12_gram141_run24_eq : (box5674_12_gram141_run16.bind (run row5674Orientation.signs 8 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93)) = box5674_12_gram141_run24 := by decide +kernel

private def box5674_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram141_run24.bind (run row5674Orientation.signs 3 0x42b7b2a7b487))).map Grid.toRows)
private def box5674_12_gram141_run32 : Option (Grid 12) := box5674_12_gram141_run32Rows.map Grid.ofRows
private theorem box5674_12_gram141_run32_eq : (box5674_12_gram141_run24.bind (run row5674Orientation.signs 3 0x42b7b2a7b487)) = box5674_12_gram141_run32 := by decide +kernel

private theorem box5674_12_gram141_run : box5674_12_gram140_left.bind (run row5674Orientation.signs 35 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b3967693b293729390739063b932b4324391) = box5674_12_gram141_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b3967693b293729390739063b932b4324391 box5674_12_gram141_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b396 box5674_12_gram141_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320 box5674_12_gram141_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93 box5674_12_gram141_run24_eq (box5674_12_gram141_run32_eq))))

def box5674_12_gram141 : Tree 12 := .close 35 0x42b7b2a7b48742b672a5a2957294b78495b3a2b3ba93647353b26492b93275907490b4305320421074b853a7a39750974097b796b3967693b293729390739063b932b4324391
private theorem box5674_12_gram141_checked : box5674_12_gram141.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram140_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram141_run (by decide +kernel)

private def box5674_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram140_right.bind (run row5674Orientation.signs 8 0x9274729342917490213074b8b796b496329672a5a295a2b3ba937693b29392639063b932))).map Grid.toRows)
private def box5674_12_gram142_run0 : Option (Grid 12) := box5674_12_gram142_run0Rows.map Grid.ofRows
private theorem box5674_12_gram142_run0_eq : (box5674_12_gram140_right.bind (run row5674Orientation.signs 8 0x9274729342917490213074b8b796b496329672a5a295a2b3ba937693b29392639063b932)) = box5674_12_gram142_run0 := by decide +kernel

private def box5674_12_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram142_run0.bind (run row5674Orientation.signs 8 0x9274729342917490213074b8b796b496329672a5))).map Grid.toRows)
private def box5674_12_gram142_run8 : Option (Grid 12) := box5674_12_gram142_run8Rows.map Grid.ofRows
private theorem box5674_12_gram142_run8_eq : (box5674_12_gram142_run0.bind (run row5674Orientation.signs 8 0x9274729342917490213074b8b796b496329672a5)) = box5674_12_gram142_run8 := by decide +kernel

private def box5674_12_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram142_run8.bind (run row5674Orientation.signs 2 0x92747293))).map Grid.toRows)
private def box5674_12_gram142_run16 : Option (Grid 12) := box5674_12_gram142_run16Rows.map Grid.ofRows
private theorem box5674_12_gram142_run16_eq : (box5674_12_gram142_run8.bind (run row5674Orientation.signs 2 0x92747293)) = box5674_12_gram142_run16 := by decide +kernel

private theorem box5674_12_gram142_run : box5674_12_gram140_right.bind (run row5674Orientation.signs 18 0x9274729342917490213074b8b796b496329672a5a295a2b3ba937693b29392639063b932) = box5674_12_gram142_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x9274729342917490213074b8b796b496329672a5a295a2b3ba937693b29392639063b932 box5674_12_gram142_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x9274729342917490213074b8b796b496329672a5 box5674_12_gram142_run8_eq (box5674_12_gram142_run16_eq))

def box5674_12_gram142 : Tree 12 := .close 18 0x9274729342917490213074b8b796b496329672a5a295a2b3ba937693b29392639063b932
private theorem box5674_12_gram142_checked : box5674_12_gram142.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram140_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram142_run (by decide +kernel)

def box5674_12_gram140 : Tree 12 := .split 16 0x759050627490b091402174b8b496b19464924291b4304230421065a743914091 3 9 (-113649184326603) box5674_12_gram141 box5674_12_gram142
private theorem box5674_12_gram140_checked : box5674_12_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram140_run box5674_12_gram140_left_eq box5674_12_gram140_right_eq box5674_12_gram141_checked box5674_12_gram142_checked

private def box5674_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram139_right.bind (run row5674Orientation.signs 8 0x904140979074402174b8b4966492429142104091))).map Grid.toRows)
private def box5674_12_gram143_run0 : Option (Grid 12) := box5674_12_gram143_run0Rows.map Grid.ofRows
private theorem box5674_12_gram143_run0_eq : (box5674_12_gram139_right.bind (run row5674Orientation.signs 8 0x904140979074402174b8b4966492429142104091)) = box5674_12_gram143_run0 := by decide +kernel

private def box5674_12_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram143_run0.bind (run row5674Orientation.signs 2 0x90414097))).map Grid.toRows)
private def box5674_12_gram143_run8 : Option (Grid 12) := box5674_12_gram143_run8Rows.map Grid.ofRows
private theorem box5674_12_gram143_run8_eq : (box5674_12_gram143_run0.bind (run row5674Orientation.signs 2 0x90414097)) = box5674_12_gram143_run8 := by decide +kernel

private theorem box5674_12_gram143_run : box5674_12_gram139_right.bind (run row5674Orientation.signs 10 0x904140979074402174b8b4966492429142104091) = box5674_12_gram143_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x904140979074402174b8b4966492429142104091 box5674_12_gram143_run0_eq (box5674_12_gram143_run8_eq)

def box5674_12_gram143 : Tree 12 := .close 10 0x904140979074402174b8b4966492429142104091
private theorem box5674_12_gram143_checked : box5674_12_gram143.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram143_run (by decide +kernel)

def box5674_12_gram139 : Tree 12 := .split 4 0xa697a397b7967693 1 9 (89479884840775) box5674_12_gram140 box5674_12_gram143
private theorem box5674_12_gram139_checked : box5674_12_gram139.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram139_run box5674_12_gram139_left_eq box5674_12_gram139_right_eq box5674_12_gram140_checked box5674_12_gram143_checked

private def box5674_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram138_right.bind (run row5674Orientation.signs 8 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b0735062409165a7a697b796907676939073))).map Grid.toRows)
private def box5674_12_gram144_run0 : Option (Grid 12) := box5674_12_gram144_run0Rows.map Grid.ofRows
private theorem box5674_12_gram144_run0_eq : (box5674_12_gram138_right.bind (run row5674Orientation.signs 8 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b0735062409165a7a697b796907676939073)) = box5674_12_gram144_run0 := by decide +kernel

private def box5674_12_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram144_run0.bind (run row5674Orientation.signs 8 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b073))).map Grid.toRows)
private def box5674_12_gram144_run8 : Option (Grid 12) := box5674_12_gram144_run8Rows.map Grid.ofRows
private theorem box5674_12_gram144_run8_eq : (box5674_12_gram144_run0.bind (run row5674Orientation.signs 8 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b073)) = box5674_12_gram144_run8 := by decide +kernel

private def box5674_12_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram144_run8.bind (run row5674Orientation.signs 8 0x90744091904174b840979074b47074b8b47074b8b052b470))).map Grid.toRows)
private def box5674_12_gram144_run16 : Option (Grid 12) := box5674_12_gram144_run16Rows.map Grid.ofRows
private theorem box5674_12_gram144_run16_eq : (box5674_12_gram144_run8.bind (run row5674Orientation.signs 8 0x90744091904174b840979074b47074b8b47074b8b052b470)) = box5674_12_gram144_run16 := by decide +kernel

private def box5674_12_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram144_run16.bind (run row5674Orientation.signs 4 0x90744091904174b8))).map Grid.toRows)
private def box5674_12_gram144_run24 : Option (Grid 12) := box5674_12_gram144_run24Rows.map Grid.ofRows
private theorem box5674_12_gram144_run24_eq : (box5674_12_gram144_run16.bind (run row5674Orientation.signs 4 0x90744091904174b8)) = box5674_12_gram144_run24 := by decide +kernel

private theorem box5674_12_gram144_run : box5674_12_gram138_right.bind (run row5674Orientation.signs 28 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b0735062409165a7a697b796907676939073) = box5674_12_gram144_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b0735062409165a7a697b796907676939073 box5674_12_gram144_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b073 box5674_12_gram144_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x90744091904174b840979074b47074b8b47074b8b052b470 box5674_12_gram144_run16_eq (box5674_12_gram144_run24_eq)))

def box5674_12_gram144 : Tree 12 := .close 28 0x90744091904174b840979074b47074b8b47074b8b052b47074b8509775907490b43095baba96b0735062409165a7a697b796907676939073
private theorem box5674_12_gram144_checked : box5674_12_gram144.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram144_run (by decide +kernel)

def box5674_12_gram138 : Tree 12 := .split 8 0x95b6b396b162b062b932b29390634391 7 9 (-49338460039981) box5674_12_gram139 box5674_12_gram144
private theorem box5674_12_gram138_checked : box5674_12_gram138.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram137_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram138_run box5674_12_gram138_left_eq box5674_12_gram138_right_eq box5674_12_gram139_checked box5674_12_gram144_checked

private def box5674_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram137_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3759353b2b06290625062b93290326032213095b653963296b29392639063b932))).map Grid.toRows)
private def box5674_12_gram145_run0 : Option (Grid 12) := box5674_12_gram145_run0Rows.map Grid.ofRows
private theorem box5674_12_gram145_run0_eq : (box5674_12_gram137_right.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3759353b2b06290625062b93290326032213095b653963296b29392639063b932)) = box5674_12_gram145_run0 := by decide +kernel

private def box5674_12_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram145_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3759353b2b06290625062b93290326032))).map Grid.toRows)
private def box5674_12_gram145_run8 : Option (Grid 12) := box5674_12_gram145_run8Rows.map Grid.ofRows
private theorem box5674_12_gram145_run8_eq : (box5674_12_gram145_run0.bind (run row5674Orientation.signs 8 0x6052603265b03210509795b3759353b2b06290625062b93290326032)) = box5674_12_gram145_run8 := by decide +kernel

private def box5674_12_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram145_run8.bind (run row5674Orientation.signs 6 0x6052603265b03210509795b3))).map Grid.toRows)
private def box5674_12_gram145_run16 : Option (Grid 12) := box5674_12_gram145_run16Rows.map Grid.ofRows
private theorem box5674_12_gram145_run16_eq : (box5674_12_gram145_run8.bind (run row5674Orientation.signs 6 0x6052603265b03210509795b3)) = box5674_12_gram145_run16 := by decide +kernel

private theorem box5674_12_gram145_run : box5674_12_gram137_right.bind (run row5674Orientation.signs 22 0x6052603265b03210509795b3759353b2b06290625062b93290326032213095b653963296b29392639063b932) = box5674_12_gram145_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x6052603265b03210509795b3759353b2b06290625062b93290326032213095b653963296b29392639063b932 box5674_12_gram145_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x6052603265b03210509795b3759353b2b06290625062b93290326032 box5674_12_gram145_run8_eq (box5674_12_gram145_run16_eq))

def box5674_12_gram145 : Tree 12 := .close 22 0x6052603265b03210509795b3759353b2b06290625062b93290326032213095b653963296b29392639063b932
private theorem box5674_12_gram145_checked : box5674_12_gram145.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram137_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram145_run (by decide +kernel)

def box5674_12_gram137 : Tree 12 := .split 0 0x0 3 9 (-97758266283148) box5674_12_gram138 box5674_12_gram145
private theorem box5674_12_gram137_checked : box5674_12_gram137.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram137_run box5674_12_gram137_left_eq box5674_12_gram137_right_eq box5674_12_gram138_checked box5674_12_gram145_checked

def box5674_12_gram131 : Tree 12 := .split 0 0x0 1 9 (70413143799421) box5674_12_gram132 box5674_12_gram137
private theorem box5674_12_gram131_checked : box5674_12_gram131.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram131_run box5674_12_gram131_left_eq box5674_12_gram131_right_eq box5674_12_gram132_checked box5674_12_gram137_checked

def box5674_12_gram109 : Tree 12 := .split 15 0x603221305320321021303210213032105062603293212130321021303296 7 9 (-72088758595504) box5674_12_gram110 box5674_12_gram131
theorem box5674_12_gram109_checked : box5674_12_gram109.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram109_run box5674_12_gram109_left_eq box5674_12_gram109_right_eq box5674_12_gram110_checked box5674_12_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
